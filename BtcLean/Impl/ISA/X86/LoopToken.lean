import BtcLean.Impl.ISA.LoopFetch
import BtcLean.Impl.ISA.LoopTable
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.NextSuccessAccess

/-!
  # The tokenizer call of btcd's Step on x86-64

  Step calls the tokenizer in the middle of a run of the script. The state of the
  loop has everything that the proof of the tokenizer needs: the linked code
  and the opcode tables are inputs, and the tokenizer record is an object that
  only Step and the tokenizer write.

  Checked claims:
  * In every state between two opcodes the call meets the contract of the
    tokenizer.
  * The tokenizer changes only its record, the stack below the frame of Step and
    one argument slot.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.Tokenizer (Input OutsideTables Published SliceHeader StackSlot word)
open BtcLean.Script (Context Token)

set_option maxRecDepth 65536

/-- What Step needs from the linked image to read an opcode. -/
structure StepCode (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- Step. -/
  step : Linked p I m (btcdAMD64EngineStepBase, btcdAMD64EngineStep)
  /-- The tokenizer. -/
  next : Linked p I m (btcdAMD64NextBase, btcdAMD64Next)
  /-- The tables of the tokenizer. -/
  tables : Opcodes p I m

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g ret : Word} {I : Word → Prop}
  {ctx : Context} {pl : Place} {pos : Nat} {m heap : Memory} {t : Token} {rest : List UInt8}
  {u : State}

/-- The stack below the caller of the tokenizer. -/
private theorem deeper (sp : Word) (k : Nat) :
    Next.frame (sp - 8) + word k = sp - word 120 + word k := by
  rw [Next.frame]
  congr 1
  rw [word]
  bv_decide

private theorem at_save (sp : Word) : sp - 8 - 8 = sp - word 120 + word 104 := by
  rw [word, word]
  bv_decide

private theorem at_link (sp : Word) : sp - 8 = sp - word 120 + word 112 := by
  rw [word, word]
  bv_decide

/-- The CALL of the tokenizer meets its contract. -/
theorem StepCode.access (c : StepCode p I u.mem) (user : Canonical p)
    (f : GoFrame p H a g I u.mem u.mem) (deep : 120 ≤ a.depth)
    (top : 16 ≤ a.top) (e : Engine p I ctx pl u.mem) (own : GoOwned p H a I (pl.vm + 176) 112 u.mem)
    (token : TokenAt pl.vm pl.text ctx.script.length pl.cap pos u.mem)
    (lt : pos < ctx.script.length) (run : Runs btcdAMD64NextBase (a.sp - 8) g u)
    (link : readLE u.mem (a.sp - 8) 8 = ret) (canonical : ret.toNat < 2 ^ 47)
    (self : u.regs 0 = pl.vm + 176) :
    Next.PushAccess p u.regs u.mem pl.text ctx.script pos pl.cap lt := by
  have low := f.callee (k := 120) (d := a.depth - 120) (top := 120 + a.top) (by omega) (by omega)
    rfl
  have mine := own.callee (k := 120) (d := a.depth - 120) (top := 120 + a.top) f (by omega)
    (by omega)
  have stack : u.regs 4 = a.sp - 8 := run.stack
  have slotL : u.regs 4 - 8 = (a.callee 120 (a.depth - 120) (120 + a.top)).sp + word 104 := by
    rw [stack]
    exact at_save a.sp
  have slotR : u.regs 4 = (a.callee 120 (a.depth - 120) (120 + a.top)).sp + word 112 := by
    rw [stack]
    exact at_link a.sp
  have slotS : Next.frame (u.regs 4) + 120 =
      (a.callee 120 (a.depth - 120) (120 + a.top)).sp + word 120 := by
    rw [stack]
    exact deeper a.sp 120
  have slotE : Next.frame (u.regs 4) + 72 =
      (a.callee 120 (a.depth - 120) (120 + a.top)).sp + word 72 := by
    rw [stack]
    exact deeper a.sp 72
  have inner (k : Nat) (fits : k + 8 ≤ 128) : k + 8 ≤ 120 + a.top := by omega
  have reads (k : Nat) (fits : k + 8 ≤ 128) :
      UserSpan p.readable ((a.callee 120 (a.depth - 120) (120 + a.top)).sp + word k) 8 :=
    user.read (low.held.high low.held.read (inner k fits))
  have writes (k : Nat) (fits : k + 8 ≤ 128) :
      UserSpan p.writable ((a.callee 120 (a.depth - 120) (120 + a.top)).sp + word k) 8 :=
    user.write (low.held.high low.held.write (inner k fits))
  have code : Span I pl.text ctx.script.length := e.code.1.mono fun _ s => s.2
  have mineI {b : Word} {n : Nat} (s : Span I b n) : DisjointRead (pl.vm + 176) 88 b n :=
    fun i hi => Nat.le_trans (by decide) (own.apart _ (s.2 i hi))
  have fixed := c.tables
  have all (x : Word) (n : Nat)
      (sel : ∀ {b : Word} {k : Nat}, Span I b k → DisjointRead x n b k) :
      OutsideTables x n pl.text ctx.script.length btcdAMD64Slot btcdAMD64OpcodesBase
        btcdAMD64SuccessBase :=
    ⟨sel code, sel (fixed.slot.mono fun _ q => q.2), sel (fixed.records.mono fun _ q => q.2),
      sel (fixed.hits.mono fun _ q => q.2)⟩
  have flag : Span I btcdAMD64Barrier 4 := fixed.barrier.mono fun _ q => q.2
  have record' (k : Nat) (fits : k + 8 ≤ 128) :
      DisjointRead ((a.callee 120 (a.depth - 120) (120 + a.top)).sp + word k) 8
        (pl.vm + 176) 88 :=
    fun i hi => mine.frame low (off := k) (l := 8) (inner k fits) i (by omega)
  have spill (k : Nat) (fits : k + 8 ≤ 128) :
      StackSlot ((a.callee 120 (a.depth - 120) (120 + a.top)).sp + word k) (pl.vm + 176) pl.text
        btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase btcdAMD64Barrier
        ctx.script.length :=
    ⟨record' k fits, all _ _ fun s => low.apart s (inner k fits), low.apart flag (inner k fits)⟩
  have text (k : Nat) (fits : k + 8 ≤ 128) :
      DisjointRead ((a.callee 120 (a.depth - 120) (120 + a.top)).sp + word k) 8
        btcdAMD64NextBase btcdAMD64Next.size := low.apart c.next.2.1 (inner k fits)
  have short := e.size
  have live := fixed.now f
  exact {
    bound := short.2.2
    fits := short.1
    limit := short.2.1
    entry := {
      text := c.next.1
      guard := by rw [run.thread]; exact user.read f.guard.2.1
      spill := by rw [slotL]; exact writes 104 (by decide)
      saved := by rw [slotL]; exact reads 104 (by decide)
      link := by rw [slotR]; exact reads 112 (by decide)
      read := by rw [self]; exact user.read (e.read.field 176 88 (by decide)) }
    lookup := (fixed.lookup user (e.code.1.mono fun _ s => s.1) _).1
    write := by rw [self]; exact user.write (e.write.field 176 88 (by decide))
    save := by rw [slotS]; exact writes 120 (by decide)
    recordRW := by rw [slotE]; exact ⟨writes 72 (by decide), reads 72 (by decide)⟩
    barrier := user.read (fixed.barrier.mono fun _ q => q.1)
    mapped := c.next.2.2
    stack := by
      have bound := f.bound
      have below : (a.sp - 8).toNat = a.sp.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
      rw [run.thread, stack, below]
      omega
    canonical := by rwa [stack, link]
    ret := by
      rw [self, slotR]
      intro i hi
      exact Nat.le_trans (by decide) ((mine.frame low (off := 112) (l := 8)
        (inner 112 (by decide))).flip i hi)
    input := by
      rw [self]
      have plus (off add : Nat) : pl.vm + BitVec.ofNat 64 off + BitVec.ofNat 64 add =
          pl.vm + BitVec.ofNat 64 (off + add) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      obtain ⟨one, two, three, four, five⟩ := token
      refine ⟨⟨one, ?_, ?_, e.code.2⟩, live.1, ?_, ?_, live.2⟩
      · exact (congrArg (readLE u.mem · 8) (plus 176 8)).trans two
      · have : readLE u.mem (pl.vm + 176 + 28) 4 = word pos :=
          (congrArg (readLE u.mem · 4) (plus 176 28)).trans four
        rw [this, signed32, word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide),
          BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega)]
      · exact (congrArg (readLE u.mem · 8) (plus 176 16)).trans three
      · exact (congrArg (readLE u.mem · 8) (plus 176 72)).trans five
    link := by rw [slotL, self]; exact spill 104 (by decide)
    spill := by rw [slotS, self]; exact spill 120 (by decide)
    recordSlot := by rw [slotE, self]; exact spill 72 (by decide)
    safe := by rw [self]; exact all _ _ mineI
    flag := by rw [self]; exact mineI flag
    code := by rw [slotL]; exact text 104 (by decide)
    text := by rw [self]; exact mineI c.next.2.1
    extra := by rw [slotS]; exact text 120 (by decide)
    recordCode := by rw [slotE]; exact text 72 (by decide)
    zero := ⟨run.low, run.high⟩ }

/-- The words that the tokenizer changes: three words of its own stack, the argument slot
of its caller and the tokenizer record. -/
def tokenWords (sp vm : Word) : List (Word × Nat) :=
  [(sp - word 120, 120), (sp, 8), (vm + 176, 88)]

/-- Before the end of the script the tokenizer returns true. It publishes the
opcode of the reference and its pushed bytes. -/
theorem StepCode.finds (c : StepCode p I u.mem) (user : Canonical p)
    (f : GoFrame p H a g I u.mem u.mem) (deep : 120 ≤ a.depth)
    (top : 16 ≤ a.top) (e : Engine p I ctx pl u.mem) (own : GoOwned p H a I (pl.vm + 176) 112 u.mem)
    (token : TokenAt pl.vm pl.text ctx.script.length pl.cap pos u.mem)
    (lt : pos < ctx.script.length)
    (read : Token.read ctx.script[pos] (ctx.script.drop (pos + 1)) = some (t, rest))
    (run : Runs btcdAMD64NextBase (a.sp - 8) g u)
    (link : readLE u.mem (a.sp - 8) 8 = ret) (canonical : ret.toNat < 2 ^ 47)
    (self : u.regs 0 = pl.vm + 176) :
    CheckedArrives p u fun s => Runs ret a.sp g s ∧ s.regs 0 = 1 ∧
      Changes (tokenWords a.sp pl.vm) u.mem s.mem ∧
      Published u.mem s.mem (pl.vm + 176) pl.text btcdAMD64Slot btcdAMD64OpcodesBase
        btcdAMD64SuccessBase btcdAMD64Barrier ctx.script pos pl.cap t rest ∧
      SliceHeader s.mem (pl.vm + 176) pl.text pos pl.cap t := by
  have access := c.access user f deep top e own token lt run link canonical self
  have stack : u.regs 4 = a.sp - 8 := run.stack
  refine from_pc run.pc (arrives_mono (Next.checked_readSlice access u.flags u.fsBase read).arrives
    fun s ⟨pc, sp, _, thread, _, low, high, yes, kept, _, done, slice⟩ => ?_)
  rw [self] at done slice
  refine ⟨⟨?_, ?_, thread.trans run.thread, low.trans run.low, high.trans run.high⟩, yes,
    fun x away => ?_, done, slice⟩
  · rw [pc, stack, link]
  · rw [sp, stack, BitVec.sub_add_cancel]
  have one {b : Word} {n : Nat} (far : n ≤ (x - b).toNat) : DisjointRead b n x 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rwa [show x + BitVec.ofNat 64 0 = x from BitVec.add_zero _]
  have below : 120 ≤ (x - (a.sp - word 120)).toNat := away _ (.head _)
  have slot : 8 ≤ (x - a.sp).toNat := away _ (.tail _ (.head _))
  have part {k : Nat} (fits : k + 8 ≤ 120) : 8 ≤ (x - (a.sp - word 120 + word k)).toNat := by
    rw [← BitVec.sub_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
    have := (x - (a.sp - word 120)).isLt
    omega
  have same := kept x 1 (by rw [self]; exact one (away _ (.tail _ (.tail _ (.head _)))))
    (by
      rw [stack, at_save]
      exact one (part (by decide)))
    (by
      rw [stack, show Next.frame (a.sp - 8) + 120 = a.sp from
        (deeper a.sp 120).trans (BitVec.sub_add_cancel _ _)]
      exact one slot)
    (by
      rw [stack, show Next.frame (a.sp - 8) + 72 = _ from deeper a.sp 72]
      exact one (part (by decide)))
  simpa [readLE] using congrArg (BitVec.setWidth 8) same

end BtcLean.Impl.ISA.X86.Loop
