import BtcLean.Impl.ISA.X86.EvalDupReturn
import BtcLean.Impl.ISA.X86.VerifySplitFinish

/-!
  # The x86-64 locking call executes OP_DUP

  The first interpreter invocation and the verifier's intervening
  writes preserve the dispatch table. The inherited stack provides
  the only source vector.

  Checked claims:
  * The second invocation returns at offset 523 with two separate
    copies of the original unlocking payload.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop ret array address : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

/-- The verifier starts with the correct linked switch table.
Its protected bytes include the readable four-byte OP_DUP entry. -/
def DupTable (p : Permissions) (live : Word → Prop) (m : Memory)
    (bias sp low err : Word) : Prop :=
  let a := bias + coreAMD64EvalScriptBase + 1094 + 0x45e312#64
  Mapped a coreAMD64EvalDispatch m ∧ Protected live low sp err a coreAMD64EvalDispatch.size ∧
    UserSpan p.readable (a + 156#64) 4

/-- The linked table and readable OP_DUP entry survive the
unlocking interpreter and the verifier's second call setup. -/
theorem DupTable.atCall (table : DupTable p live m bias sp low (r 9))
    (reads : ∀ a k, Protected live low sp (r 9) a k → readLE s.mem a k = readLE m a k)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s) :
    let a := bias + coreAMD64EvalScriptBase + 1094 + 0x45e312#64
    Mapped a coreAMD64EvalDispatch s.mem ∧
      Eval.Numeric.SeparateData s.regs sp (r 9) a coreAMD64EvalDispatch.size ∧
      DisjointRead low 136 a coreAMD64EvalDispatch.size ∧ UserSpan p.readable (a + 156#64) 4 := by
  let a := bias + coreAMD64EvalScriptBase + 1094 + 0x45e312#64
  obtain ⟨mapped, safe, read⟩ := table
  have image : Mapped a coreAMD64EvalDispatch s.mem := by
    intro i hi
    have eq := reads _ _ (safe.field i 1 (by omega))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    apply Eq.trans _ (mapped i hi)
    simpa [a, word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  have apart : Eval.Numeric.SeparateData s.regs sp (r 9) a coreAMD64EvalDispatch.size := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, record, _⟩ := call
    unfold Eval.Numeric.SeparateData
    rw [record]
    exact ⟨stackPrefix safe.2.2.1 (by decide), outside_outputs safe.2.2 (.inr rfl)⟩
  exact ⟨image, apart, safe.2.1, read⟩

/-- The locking interpreter reaches both copies, temporary release
and its checked RET, with the new two-slot main stack. -/
def DupPushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs err fresh ptr array address : Word)
    (bytes : List UInt8) (s t : State) : Prop :=
  (∃ back last, Eval.Dup.Calls p live response bias move sp low fs (s.regs 7)
    fresh ptr array address bytes s back ∧
    CheckedTrace p back last ∧ firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧
    CheckedStep p last t) ∧
  LockPair p live bias sp low fs err ptr array address bytes bytes s t

/-- Unlocking has left one item on the stack. The new locking
script reads OP_DUP and returns two copies of that item. -/
theorem SplitReady.duplicate
    (h : SplitReady p live bias sp low fs canary ret data stop r m fresh ptr bytes [0x76] s)
    (frame : Span live sp 2640) (scratch : Span live low 136)
    (nonempty : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (table : DupTable p live m bias sp low (r 9))
    (runtime : Eval.Dup.Runtime p live response bias move sp low fs (s.regs 7) fresh ptr bytes s) :
    ∃ array address t, DupPushed p live response bias move sp low fs (r 9)
      fresh ptr array address bytes s t := by
  obtain ⟨image, apart, gap, read⟩ := table.atCall h.passed.reads h.passed.call
  obtain ⟨array, address, back, calls, last, t, trace, retOp, step, success⟩ :=
    Eval.Dup.returns_dup (f := s.flags) (fn := move) (response := response) h.program h.inputs
      (h.prior frame scratch nonempty) bound image apart
      (Eval.Numeric.childGap h.inputs.copy.depth gap) read (by rw [h.state]; exact runtime)
  rw [h.state] at calls
  exact ⟨array, address, t, ⟨back, last, calls, trace, retOp, step⟩, success⟩

end BtcLean.Impl.ISA.X86.Verify
