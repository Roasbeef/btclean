import BtcLean.Impl.ISA.GoDeeper
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.TaprootInput

/-!
  # The call of writeDigestExtensions on x86-64

  The last part of the BIP341 message belongs to the BIP342 extension. The
  function passes its options and its buffer to writeDigestExtensions, which
  opens a frame of 56 bytes below the saved base pointer and the return
  address. It then tests the extension flag.

  Checked claims:
  * The callee starts with the words of the caller's frame and with room for
    its own calls.
  * It reaches the writes exactly for a script path spend.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize

set_option maxRecDepth 32768

/-- The linked address of writeDigestExtensions. -/
abbrev there : Word := btcdAMD64WriteDigestExtensionsBase

/-- The state in writeDigestExtensions, seen from the base of its frame. -/
abbrev Inner := StageIn 344 (lowered 72 area)

/-- The words that the callee saves, its return address, and the words of its
caller. -/
abbrev passed (o back : Word) (l : Fields) : Fields :=
  (88, 8, o) :: (80, 8, btcdAMD64WriterITabBase) :: (64, 8, back) :: Fields.lowered 72 l

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8}
  {s : State} {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

/-- A word that the frame holds becomes a known word. -/
theorem learn {top : Nat} {area : List (Nat × Nat)} {l : Fields} {m : Memory} {x : Word}
    (h : Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o l cost msg m) (off k : Nat)
    (inner : off + k ≤ top) (value : readLE m (sp + word off) k = x) :
    Seat writerAssert p H ⟨sp, depth, top⟩ g I start area o ((off, k, x) :: l) cost msg m :=
  ⟨{ h.locals with
    holds := fun f mem => (List.mem_cons.mp mem).elim (fun same => same ▸ value)
      (h.locals.holds f)
    inside := fun f mem => (List.mem_cons.mp mem).elim (fun same => same ▸ inner)
      (h.locals.inside f) }, h.buffer⟩

local notation "At" => Stage p H sp g depth I start o
local notation "fields" => located link q o v kind i start

/-- The function passes the options, the writer table and the buffer. -/
private theorem pass (h : At (Runs (here + 1743) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      At (Calls there (here + 1768) sp g) fields cost size msg u ∧ u.regs 0 = q ∧
        u.regs 3 = btcdAMD64WriterITabBase ∧ u.regs 1 = o := by
  refine from_pc h.run.pc ?_
  have frame := h.seat.locals.frame
  have text := env.code.now frame
  have ex := env.code.1
  have run := h.run
  dsimp only at text ex
  have object : readLE s.mem (sp + 88) 8 = q := h.know (88, 8, _) (by field_mem)
  have cell : readLE s.mem (sp + 168) 8 = o := h.know (168, 8, _) (by field_mem)
  x86_block text
  simp only [zeroAdd, run.stack, object, cell]
  exact ⟨h.get env.user (by decide), h.get env.user (by decide), below env.user frame env.push,
    by dsimp only; decide, _, .refl, asks h.seat env.push h.short (enters% run) (by decide), rfl,
    by change here + _ = _; decide, rfl⟩

/-- The callee opens its frame. -/
private theorem openFrame {back : Word} (h : At (Calls there back sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (deep : 72 ≤ depth)
    (table : s.regs 3 = btcdAMD64WriterITabBase) (arg : s.regs 1 = o) :
    CheckedArrives p s fun u =>
      Inner p H (sp - word 72) g (depth - 72) I start o (Runs (there + 28) (sp - word 72) g)
        (passed o back fields) cost size msg u ∧ u.regs 0 = s.regs 0 ∧
        u.regs 3 = btcdAMD64WriterITabBase ∧ u.regs 1 = o := by
  refine from_pc h.run.run.pc ?_
  have frame := h.seat.locals.frame
  have linked := env.texts (there, btcdAMD64WriteDigestExtensions) (by simp [texts])
  have text := linked.now frame
  have ex := linked.1
  have run := h.run.run
  dsimp only at text ex
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound
  have low : (sp - 8).toNat = sp.toNat - 8 := StackArea.below_nat (k := 8) (by omega)
  have from_ : sp - 8 = sp - word 72 + word 64 := by simp only [word]; bv_decide
  have bp : sp - 8 - 8 = sp - word 72 + word 56 := by simp only [word]; bv_decide
  have at_ : sp - word 72 + word 56 - 56 = sp - word 72 := by simp only [word]; bv_decide
  have seat : Seat writerAssert p H ⟨sp - word 72, depth - 72, 344⟩ g I start (lowered 72 area) o
      ((64, 8, back) :: Fields.lowered 72 fields) cost msg s.mem :=
    learn (h.seat.deeper (k := 72) deep rfl) 64 8 (by change 64 + 8 ≤ 344; decide)
      (from_ ▸ h.run.link)
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨env.user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [low]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine keep env.user seat linked 56 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q0 seat text => ?_
  have seat := seat.forget (l' := (64, 8, back) :: Fields.lowered 72 fields) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, at_, table]
  refine keep env.user seat linked 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q1 seat text => ?_
  x86_block text
  simp only [zeroAdd, arg]
  refine keep env.user seat linked 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun q2 seat text => ?_
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, seat, h.short⟩, rfl, table, arg⟩

/-- The callee tests the extension flag. -/
private theorem test {back : Word} {l : Fields} {depth' : Nat}
    (h : Inner p H sp g depth' I start o (Runs (there + 28) sp g) (passed o back l) cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (arg : s.regs 0 = q)
    (table : s.regs 3 = btcdAMD64WriterITabBase) (last : s.regs 1 = o) :
    CheckedArrives p s fun u =>
      Inner p H sp g depth' I start o
        (Runs (if ext.isSome then there + 49 else there + 263) sp g) (passed o back l) cost size
        msg u ∧ u.regs 0 = q ∧ u.regs 3 = btcdAMD64WriterITabBase ∧ u.regs 1 = o := by
  refine from_pc h.run.pc ?_
  have linked := env.texts (there, btcdAMD64WriteDigestExtensions) (by simp [texts])
  have text := linked.now h.seat.locals.frame
  have ex := linked.1
  have run := h.run
  dsimp only at text ex
  have options := env.inputs.options
  have bytes : Span (fun x => p.readable x ∧ I x) q 1 := by
    simpa using options.object.field 0 1 (by decide)
  have flag : readLE s.mem q 1 = if ext.isSome then 1 else 0 := by
    rw [h.seat.locals.frame.read (bytes.mono fun _ h => h.2)]
    have byte : readLE start q 1 = (start q).zeroExtend 64 := by simp [readLE]
    rw [byte, options.flag]
    split <;> rfl
  x86_block text
  simp only [zeroAdd, addZero, arg, flag]
  refine ⟨env.user.read (bytes.mono fun _ h => h.1), ?_⟩
  cases ext with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, h.goto (run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl, arg,
      table, last⟩
  | some x =>
    simp only [Option.isSome_some, ↓reduceIte]
    rw [ite_eq_right (by decide)]
    x86_block text
    exact ⟨by dsimp only; decide, _, .refl, h.goto (run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl, arg,
      table, last⟩

/-- The function enters writeDigestExtensions, which tests the flag. -/
theorem Stage.flag (h : At (Runs (here + 1743) sp g) fields cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (deep : 72 ≤ depth)
    (next : ∀ t, Inner p H (sp - word 72) g (depth - 72) I start o
        (Runs (if ext.isSome then there + 49 else there + 263) (sp - word 72) g)
        (passed o (here + 1768) fields) cost size msg t →
      t.regs 0 = q → t.regs 3 = btcdAMD64WriterITabBase → t.regs 1 = o →
      Served p lib post t) : Served p lib post s := by
  refine .block (pass h env) fun t ⟨ht, t0, t3, t1⟩ => ?_
  refine .block (openFrame ht env deep t3 t1) fun u ⟨hu, u0, u3, u1⟩ => ?_
  exact .block (test hu env (u0.trans t0) u3 u1) fun w ⟨hw, w0, w3, w1⟩ => next w hw w0 w3 w1

end BtcLean.Impl.ISA.X86.Taproot
