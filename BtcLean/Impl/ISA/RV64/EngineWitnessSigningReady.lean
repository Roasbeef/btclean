import BtcLean.Impl.ISA.RV64.EngineWitnessSigningView

/-!
  # The completed working transaction at the shared continuation

  Checked claims:
  * The actual saved method chooses the input table.
  * The selected index bounds both ends of its singleton slice.
  * The edited rows and caller survive either branch.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z w : State}

/-- The working transaction and caller immediately after the input-slice decision. -/
structure SigningReady (body : TxBody) (i : Nat) (method : UInt8) (ptr : Word)
    (len : Nat) (z w : State) : Prop where
  /-- Both branches converge at the digest allocation path. -/
  pc : w.pc = btcdRV64CalcSignatureHashBase + 460
  /-- The stack and thread registers are intact. -/
  caller : w.regs 2 = signingSP ∧ w.regs 27 = 0x6000
  /-- The selected index still names the original input. -/
  selected : w.regs 9 = word i
  /-- The method controls the two slice lengths. -/
  header : SigningView body i method w.mem
  /-- Both edited arrays survive the input choice. -/
  data : SigningData body i ptr len body.inputs.val.length
    (TxCopy.sequenceCount method.toUInt32 body.inputs.val.length)
    (TxCopy.blankCount i method.toUInt32) w.mem
  /-- Saved caller and method words remain readable. -/
  frame : SigningFrame z.mem w.mem

/-- The selected input exists. Its successor fits the measured capacity,
and the three actual writes point the caller at just that input. -/
theorem SigningState.slice (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (work : SigningState body i method ptr code.length z
      (TxCopy.sequenceCount method.toUInt32 body.inputs.val.length)
      (TxCopy.blankCount i method.toUInt32) w)
    (only : anyoneCanPay method.toUInt32) (pc : w.pc = btcdRV64CalcSignatureHashBase + 426) :
    ∃ b, CheckedTrace permissions w b ∧ SigningReady body i method ptr code.length z b := by
  have img := entry.signing.after (copied.kept.kept.trans work.frame.kept)
  have valid := entry.tx.valid
  have small := entry.tx.limits.inputs
  have inc : w.regs 9 + 1 = word (i + 1) := by
    rw [work.selected, word, word, BitVec.ofNat_add]
    rfl
  obtain ⟨u, test, loc, top, room, pick, g, mem⟩ :=
    signingAnyoneBounds (p := permissions) img.1 img.2.1 work.caller.1
      (readable (by decide)) (by decide)
      (by rw [inc, work.header.capacity]; simp only [word, BitVec.toNat_ofNat]; omega)
      (by rw [inc, work.selected]; simp only [word, BitVec.toNat_ofNat]; omega)
  rw [← pc] at test
  obtain ⟨b, step, pos, sp, index, thread, out⟩ :=
    signingAnyoneStore img.1 img.2.1 top (readable (by decide)) (by decide)
      (writable (by decide) (by decide))
      (separate (by decide) (by decide +kernel) (by decide +kernel))
  rw [← loc, ← mem] at step
  have delta : word body.inputs.val.length - word i = word (body.inputs.val.length - i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have addr : TxCopy.inputTable + (word i <<< 3) = TxCopy.inputTable + word (8 * i) := by
    rw [BitVec.add_comm, cloneAddress]
  rw [room, pick, work.selected, work.header.capacity, work.header.inputs, delta, addr] at out
  refine ⟨b, test.trans step, pos, ⟨sp, thread.trans (g.trans work.caller.2)⟩,
    index.trans (pick.trans work.selected), ?_, ?_, ?_⟩
  · rw [out]
    exact work.header.one only
  · rw [out]
    exact work.data.lower signingOne_frame (by decide)
  rw [out]
  exact work.frame.trans signingOne_kept

/-- The saved method selects the full input table or the checked
singleton update on this same caller's copied transaction. -/
theorem SigningState.ready (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (work : SigningState body i method ptr code.length z
      (TxCopy.sequenceCount method.toUInt32 body.inputs.val.length)
      (TxCopy.blankCount i method.toUInt32) w)
    (pc : w.pc = btcdRV64CalcSignatureHashBase + 414) :
    ∃ b, CheckedTrace permissions w b ∧ SigningReady body i method ptr code.length z b := by
  have img := entry.signing.after (copied.kept.kept.trans work.frame.kept)
  obtain ⟨u, test, loc, sp, _, idx, thread, mem⟩ :=
    signingAnyone (p := permissions) img.1 img.2.1 work.caller.1 (readable (by decide))
      (by decide) (signingWholeMethod (work.frame.slots copied.slots))
  rw [← pc] at test
  have stay := work.same sp thread idx mem
  by_cases only : anyoneCanPay method.toUInt32
  · rw [ite_eq_left only] at loc
    obtain ⟨b, step, result⟩ := stay.slice entry copied only loc
    exact ⟨b, test.trans step, result⟩
  rw [ite_eq_right only] at loc
  exact ⟨u, test, loc, stay.caller, stay.selected, stay.header.full only, stay.data, stay.frame⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
