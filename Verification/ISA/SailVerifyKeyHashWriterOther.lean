import SailVerifyKeyHashWriterChosen

/-!
  # Pairing the remaining inputs

  Checked claims:
  * The blank script count and the retained or zero sequence
    use the reached continuation of the two outpoint writes.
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

/-- Both sequence branches end with the actual four-byte
write and checked advance to the next row. -/
theorem finishRow
    (run : WriteThrough bytes chunk ret s fun back =>
      ∃ out, CheckedTrace permissions back out ∧ P out)
    (step : ∀ t, Path s t → P t → Q t) :
    WriteThrough bytes chunk ret s fun back =>
      ∃ out, CheckedTrace permissions back out ∧ Q out := by
  apply write run
  rintro back prefixRun ⟨out, trace, more⟩
  exact ⟨out, trace, step out (prefixRun.trans (segment trace)) more⟩

/-- A nonselected row uses the measured zero script length.
The method selects which four bytes follow this write. -/
theorem other (run : OtherThrough bytes input method s P)
    (step : ∀ t, Path s t → P t → Q t) : OtherThrough bytes input method s Q := by
  apply point run
  rintro mid before ⟨call, trace, count⟩
  refine ⟨call, trace, ?_⟩
  apply compact count
  rintro counted prefixRun ⟨start, after, branch⟩
  refine ⟨start, after, ?_⟩
  have soFar := ((before.trans (segment trace)).trans prefixRun).trans (segment after)
  dsimp only
  split at branch <;> rename_i choose
  · rw [ite_eq_left choose]
    exact finishRow branch fun out sent => step out (soFar.trans sent)
  rw [ite_eq_right choose]
  exact finishRow branch fun out sent => step out (soFar.trans sent)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.finishRow
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.other

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
