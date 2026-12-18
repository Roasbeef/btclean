import SailVerifyKeyHashWriterThrough

/-!
  # Pairing count and length encodings

  Checked claims:
  * Every admissible CompactSize path includes the first write,
    the second where required, and the checked return to the caller.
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
variable {nested : Bool}

/-- Both forms of CompactSize extend the measured caller under
every admissible response. The nested stack bound is unchanged. -/
theorem compact (run : CompactThrough bytes n ret s P nested)
    (step : ∀ t, Path s t → P t → Q t) :
    CompactThrough bytes n ret s Q nested := by
  obtain ⟨entry, call, first, request, after⟩ := run
  refine ⟨entry, call, first, request, ?_⟩
  intro u reply
  have prefixRun := send first request reply
  specialize after u reply
  by_cases small : n < 253
  · rw [ite_eq_left small] at after ⊢
    obtain ⟨out, path, post, next⟩ := after
    exact ⟨out, path, post, step out (prefixRun.trans (segment path)) next⟩
  rw [ite_eq_right small] at after ⊢
  obtain ⟨other, second, payload, more⟩ := after
  refine ⟨other, second, payload, ?_⟩
  intro v response
  obtain ⟨out, path, post, next⟩ := more v response
  have sent := prefixRun.trans (send second payload response)
  exact ⟨out, path, post, step out (sent.trans (segment path)) next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer.compact

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Writer
