import SailVerifyKeyHashWriterCompact

/-!
  # Pairing the outpoint and selected input

  Checked claims:
  * The position and original method select a measured outpoint.
    The chosen script, length and sequence reach the next cursor.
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

/-- Both admitted writes occur on the same path, first the
transaction hash and then the previous output index. -/
theorem point (run : PairThrough bytes input method s P)
    (step : ∀ t, Path s t → P t → Q t) : PairThrough bytes input method s Q := by
  apply write run
  intro mid before rest
  exact write rest fun t after => step t (before.trans after)

/-- A signature script's two scans and its length encoding
precede the payload and sequence on each admitted response. -/
theorem chosen (run : ChosenThrough bytes hash input method s P)
    (step : ∀ t, Path s t → P t → Q t) : ChosenThrough bytes hash input method s Q := by
  apply point run
  rintro mid before ⟨call, scan, count⟩
  refine ⟨call, scan, ?_⟩
  apply compact count
  rintro counted prefixRun ⟨start, second, payloadRun⟩
  apply Exists.intro start
  refine ⟨second, ?_⟩
  apply write payloadRun
  rintro written sendPath ⟨copy, payloadEnd, sequenceRun⟩
  refine ⟨copy, payloadEnd, ?_⟩
  apply write sequenceRun
  rintro after sequencePath ⟨out, back, more⟩
  have scripts := ((segment scan).trans prefixRun).trans (segment second)
  have data := (sendPath.trans (segment payloadEnd)).trans sequencePath
  exact ⟨out, back, step out (((before.trans scripts).trans data).trans (segment back)) more⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.point
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.chosen

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
