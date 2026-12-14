import BtcLean.Impl.ISA.X86.ExecuteEntry

/-!
  # Reusing the x86-64 constructor stack for Execute

  Execute starts with a new return address in the old constructor
  link slot. The stack region used through the first tokenizer call
  spans the previous parser frame and part of the constructor frame.

  Checked claims:
  * The stack has 440 accessible bytes and stays clear of protected
    ranges outside the constructor frame.
  * A returned engine reaches the first Step call through the linked
    wrapper and loop, with the new return address still present.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine (Clear child child_top StackClear Parsing Success Setup)

set_option maxRecDepth 32768

variable {old a : Word} {n : Nat} {allow : Word → Prop}

/-- The caller pushes a fresh link into the prior constructor link slot. -/
theorem caller (old : Word) : child old + 432 = old + 200 := by
  exact (BitVec.add_assoc (child old) 232 200).symm.trans
    (congrArg (· + 200) (child_top old))

private theorem upper {i : Nat} (ge : 232 ≤ i) :
    child old + BitVec.ofNat 64 i = old + BitVec.ofNat 64 (i - 232) := by
  conv => rhs; lhs; rw [← child_top old]
  rw [BitVec.add_assoc]
  apply congrArg (fun x => child old + x)
  change BitVec.ofNat 64 i = BitVec.ofNat 64 232 + _
  rw [← BitVec.ofNat_add, Nat.add_sub_of_le ge]

/-- The old parser and constructor regions cover the 440 bytes
from the parser's base to the end of the incoming Execute link. -/
theorem region (low : Span allow (child old) 256) (high : Span allow old 296) :
    Span allow (child old) 440 := by
  constructor
  · have fit := low.1
    have more := high.1
    have eq := congrArg BitVec.toNat (child_top old)
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
      change (child old).toNat + 232 < 2 ^ 64
      omega)] at eq
    change (child old).toNat + 232 = old.toNat at eq
    omega
  intro i hi
  by_cases ge : 232 ≤ i
  · rw [upper ge]
    exact high.2 _ (by omega)
  exact low.2 i (by omega)

/-- A range clear of the constructor and parser is clear of the
shared execution frame. -/
theorem separate (clear : Clear old a n) :
    DisjointRead (child old) 440 a n := by
  apply DisjointRead.flip
  intro i hi
  by_cases ge : 232 ≤ i
  · rw [upper ge]
    exact clear.1.flip _ (by omega)
  exact clear.2.1.flip i (by omega)

/-- Stack checks within the region are above the original parser guard. -/
theorem enough {sp guard off : Word} (low : Span allow sp 440)
    (room : guard.toNat < sp.toNat) (fits : off.toNat < 440) :
    guard.toNat < (sp + off).toNat := by
  have bound := low.1
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

variable {p : Permissions} {m : Memory} {r : Nat → Word} {s : State}
  {sp fs vm pair script len cap main alt : Word} {live : Word → Prop} {pk : List UInt8}

/-- The caller pushes the new link before invoking Execute. -/
def incoming (m : Memory) (sp ra : Word) : Memory :=
  storeLE 8 m (sp + 432) ra

/-- The link push leaves all memory outside the execution frame unchanged. -/
theorem incoming_framed (m : Memory) (sp ra : Word) :
    Framed m (incoming m sp ra) sp 440 :=
  Framed.write (by decide) (fun _ _ _ => rfl)

/-- The wrapper and loop keep the caller's incoming return address. -/
theorem saved_link (m : Memory) (sp vm bp ra : Word) :
    readLE (saved (incoming m sp ra) sp vm bp) (sp + 432) 8 = ra := by
  simp (disch := decide) only [saved, wrapper, incoming, DisjointRead.read_field, Scan.read_eight]

/-- Invoke Execute on the engine already returned in RAX. The caller
pushes the next return address and leaves the other registers intact. -/
def invoke (s : State) (ra : Word) : State :=
  ⟨btcdAMD64ExecuteBase, put s.regs 4 (s.regs 4 - 8), s.flags,
    storeLE 8 s.mem (s.regs 4 - 8) ra, s.fsBase⟩

/-- The wrapper and loop reach Step using only the parser image,
guard and shared stack permissions, for any script width. -/
theorem toStepWith {data : Word} (h : Success p live old fs vm pair m r script len cap main alt s)
    (env : Setup p live old m) (ctx : NewEngine.ParserImage p live m old (r 14))
    (access : Parse.Readable p (child old) (r 14) data pk)
    (outer : Loaded live old m btcdAMD64ExecuteBase btcdAMD64Execute
      (UserSpan p.executable btcdAMD64ExecuteBase btcdAMD64Execute.size))
    (inner : Loaded live old m btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop
      (UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size))
    (free : StackClear live old) (clear : Clear old vm 440)
    (top : r 4 = old + 200) (ra : Word) :
    CheckedArrives p (invoke s ra)
      (AtStep (incoming s.mem (child old) ra) (child old) fs vm (r 5) (r 14)) := by
  obtain ⟨version, callback⟩ := ordinary h
  obtain ⟨_, stack, bp, thread, seg, lo, hi, ptr, _, _, _, _, _, data⟩ := h
  have rsp : s.regs 4 - 8 = child old + 432 := by
    rw [stack, BitVec.add_sub_cancel, top, caller]
  let rs := put s.regs 4 (child old + 432)
  have start : invoke s ra = ⟨btcdAMD64ExecuteBase, rs, s.flags,
      incoming s.mem (child old) ra, fs⟩ := by
    simp only [invoke, rsp, seg, rs, incoming]
  rw [start]
  have write : UserSpan p.writable (child old) 440 := region access.layout.write env.write
  have apart := separate clear
  have safe := separate (free _ _ outer.2.2.1 outer.2.2.2)
  have loopSafe := separate (free _ _ inner.2.2.1 inner.2.2.2)
  have guardSafe := separate (free _ _ ctx.guard ctx.apart)
  have framed := incoming_framed s.mem (child old) ra
  have image := framed.mapped safe (outer.after data.kept).1
  have loaded := framed.mapped loopSafe (inner.after data.kept).1
  have g : rs 14 = r 14 := thread
  have room : (readLE (incoming s.mem (child old) ra) (r 14 + 16) 8).toNat <
      (child old).toNat := by
    rw [framed _ _ guardSafe, data.kept _ _ ctx.guard ctx.apart]
    exact ctx.room
  obtain ⟨initial, ⟨pc, regs, flags, out, tls⟩, trace, addr, pos, base, engine, tg, segment,
    l, u, mem⟩ :=
    enter (r := rs) (f := s.flags) (fs := fs) image outer.2.1 safe write data.engine.1.2.1
      apart ((framed _ _ (apart.field 80 2 (by decide))).trans version)
      ((framed _ _ (apart.field 432 8 (by decide))).trans callback) rfl ptr
      (by rw [g]; exact access.guard) (by rw [g]; exact enough write room (by decide))
  dsimp only at addr pos base engine tg segment l u mem
  have rbp : rs 5 = r 5 := bp
  rw [rbp] at mem
  subst pc out tls
  have pushed := (loaded.afterStore 8 (r 5) (loopSafe.storeField 424 8 (by decide))).afterStore
    8 (btcdAMD64ExecuteBase + 48) (loopSafe.storeField 408 8 (by decide))
  have guard := tg.trans g
  have run := firstStep (f := flags) (fs := fs) (m := incoming s.mem (child old) ra)
    (bp := r 5) pushed inner.2.1 loopSafe write (by rw [guard]; exact access.guard)
    (by rw [guard]; exact guardSafe) (by rw [guard]; exact enough write room (by decide))
    pos base engine (l.trans lo) (u.trans hi)
  rw [guard] at run
  obtain ⟨_, t, tail, ok⟩ := run
  exact ⟨initial, t, trace.trans tail, ok⟩

/-- The returned receiver reaches the first Step through the ordinary
wrapper and loop. The parser's frame and guard suffice for both calls. -/
theorem toStep (h : Success p live old fs vm pair m r script len cap main alt s)
    (env : Setup p live old m) (ctx : Parsing p live m old (r 14) (r 0) pk)
    (outer : Loaded live old m btcdAMD64ExecuteBase btcdAMD64Execute
      (UserSpan p.executable btcdAMD64ExecuteBase btcdAMD64Execute.size))
    (inner : Loaded live old m btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop
      (UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size))
    (free : StackClear live old) (clear : Clear old vm 440)
    (top : r 4 = old + 200) (ra : Word) :
    CheckedArrives p (invoke s ra)
      (AtStep (incoming s.mem (child old) ra) (child old) fs vm (r 5) (r 14)) :=
  toStepWith h env ctx.image ctx.access outer inner free clear top ra

end BtcLean.Impl.ISA.X86.Execute
