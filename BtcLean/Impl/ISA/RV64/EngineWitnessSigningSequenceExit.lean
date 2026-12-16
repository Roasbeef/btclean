import BtcLean.Impl.ISA.RV64.EngineWitnessSigningSequence
import BtcLean.Impl.ISA.Spend.TxCopySigning

/-!
  # Completing the NONE and SINGLE sequence loops

  Checked claims:
  * Each active loop processes exactly the original input count.
  * Every method reaches the same checked input-slice decision.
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

variable {blank : Nat} {y z w : State}

/-- Each cursor step decreases the number of unvisited copied inputs.
The last test has no associated row access. -/
theorem SigningState.remaining (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    {n : Nat} {w : State} (work : SigningState body i method ptr code.length z n blank w)
    (position : SigningSequenceAt body method n w) (le : n ≤ body.inputs.val.length) :
    ∃ b, CheckedTrace entry.space.outputs.grant w b ∧
      SigningState body i method ptr code.length z body.inputs.val.length blank b ∧
      SigningSequenceAt body method body.inputs.val.length b := by
  by_cases eq : n = body.inputs.val.length
  · subst n
    exact ⟨w, .refl, work, position⟩
  have lt := lt_of_le_of_ne le eq
  obtain ⟨u, path, more, pos⟩ := work.sequence entry copied position lt
  obtain ⟨b, last, full⟩ := more.remaining entry copied pos lt
  exact ⟨b, path.trans last, full⟩
termination_by body.inputs.val.length - n

/-- All three modes reach the same input-slice test. NONE and SINGLE
have zero sequences outside the selected input, while the other modes
retain every original sequence. -/
theorem SigningState.sequences (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (work : SigningState body i method ptr code.length z 0 blank w)
    (choice : SigningSequenceChoice body method w) :
    ∃ x v, CheckedTrace entry.space.outputs.grant w x ∧ CheckedTrace permissions x v ∧
      SigningState body i method ptr code.length z
        (TxCopy.sequenceCount method.toUInt32 body.inputs.val.length) blank v ∧
      v.pc = btcdRV64CalcSignatureHashBase + 414 := by
  unfold SigningSequenceChoice at choice
  unfold TxCopy.sequenceCount
  split at choice
  · rename_i active
    rw [ite_eq_left active]
    obtain ⟨x, path, full, pc, count, idx⟩ := work.remaining entry copied choice (Nat.zero_le _)
    have img := entry.signing.after (copied.kept.kept.trans full.frame.kept)
    obtain ⟨v, step, loc, regs, mem⟩ :=
      signingSequenceExit (p := permissions) (isNone method.toUInt32) img.1 img.2.1
        (idx.trans count.symm)
    rw [← pc] at step
    exact ⟨x, v, path, step, full.same (by rw [regs, full.caller.1])
      (by rw [regs]) (by rw [regs]) mem, loc⟩
  rename_i other
  rw [ite_eq_right other]
  exact ⟨w, w, .refl, .refl, work, choice⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
