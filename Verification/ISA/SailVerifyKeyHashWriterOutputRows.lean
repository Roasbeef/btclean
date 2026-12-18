import SailVerifyKeyHashWriterBlank

/-!
  # Pairing the effective output loop

  Checked claims:
  * The effective count and original signing mode retain
    the ordered original or blank output paths for every
    admitted response.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open VerifySplitFixture.KeyHash.LegacyWriter
open VerifySplitFixture.KeyHash.LegacyWriter.Modes
open Tokenizer (word)

set_option maxRecDepth 65536

variable {bytes chunk hash signature : List UInt8} {s t u v w a b entry : State}
  {method : UInt8} {i j n : Nat} {ret : Word} {P Q : State → Prop}
  {body : TxBody} {tx : Tx} {input : TxIn} {coin : Coin} {token key : Script.Token}
  {size : hash.length = 20} {verdict : Bool}

/-- Only SINGLE rows before the original index use the checked
substitution. The other rows use the original payload. -/
theorem outputRow (run : Modes.OutputIteration body i j method bytes s P)
    (step : ∀ t, Path s t → P t → Q t) :
    Modes.OutputIteration body i j method bytes s Q := by
  obtain ⟨active, branch⟩ := run
  refine ⟨active, ?_⟩
  split at branch <;> rename_i choose
  · rw [ite_eq_left choose]
    exact blank branch step
  rw [ite_eq_right choose]
  exact original branch step

/-- Every admitted output response reaches the same next row
as the checked execution, including an empty effective count. -/
theorem outputRows (run : Modes.OutputRows body i method hash signature size j n s P)
    (step : ∀ t, Path s t → P t → Q t) :
    Modes.OutputRows body i method hash signature size j n s Q := by
  induction n generalizing j s with
  | zero =>
    rw [Modes.OutputRows] at run ⊢
    exact step s .refl run
  | succ n ih =>
    rw [Modes.OutputRows] at run ⊢
    apply outputRow run
    intro t row rest
    exact ih rest fun out tail => step out (row.trans tail)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.outputRow
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.outputRows

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
