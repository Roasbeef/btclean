import SailVerifyKeyHashWriterOutput

/-!
  # Pairing the earlier SINGLE outputs

  Checked claims:
  * Every blank output uses the linked all-ones amount
    and empty count, then returns via the blank-row link.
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

/-- Each blank row returns to the measured +1214 caller after
both admitted responses and advances on the original path. -/
theorem blank (run : BlankStep bytes s P)
    (step : ∀ t, Path s t → P t → Q t) :
    BlankStep bytes s Q := by
  obtain ⟨call, first, value⟩ := run
  refine ⟨call, first, ?_⟩
  apply write value
  rintro back sent ⟨start, second, count⟩
  refine ⟨start, second, ?_⟩
  apply compact count
  rintro counted sized ⟨returned, done, link, out, exit, more⟩
  have amount := ((segment first).trans sent).trans (segment second)
  have tail := segment (done.trans exit)
  exact ⟨returned, done, link, out, exit, step out ((amount.trans sized).trans tail) more⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.blank

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
