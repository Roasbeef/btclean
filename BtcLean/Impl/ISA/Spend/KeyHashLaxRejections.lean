import BtcLean.Impl.ISA.Spend.KeyHashRegularRejections
import BtcLean.Impl.ISA.Spend.KeyHashFailedSingle
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxRefusal
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxRejectRegular
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxRejectSingle

/-!
  # Four public rejections for a failed lax parse

  The parser result applies to the entire pushed body except
  the method byte. An empty body and a malformed length are
  covered by the same independent failure condition.

  Checked claims:
  * Both btcd and both Core calls reject at the selected public interfaces.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (LaxFields Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- The method and selected index fix the two Core signing paths
even when the key or signature parser rejects. -/
def LaxFailedPaths (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (method : UInt8) (choices : LegacyScratch) :
    Btcd.RiscV.State → X86.State → Btcd.RiscV.State → X86.State → Prop :=
  if Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    SingleFailedPaths encode tx i input coin hash signature key method
  else
    RegularFailedPaths encode tx i input coin hash signature key method choices

/-- A failed key parse or an unsuccessful lax signature parse
makes all four callers reject the selected input. Both Core
callers return after the same signing choice, while the two
btcd parsers reject before requesting a digest. -/
theorem reject_lax_four_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (bad : keyParses key.data = false ∨ Der.parseLax signature.data.dropLast = none)
    (choices : LegacyScratch) :
    scriptCheck .none coins i tx = false ∧
      ∃ rv x rc xc, LaxFailedPaths encode tx i input coin hash signature key method choices
        rv x rc xc ∧ PublicVerdicts tx i input hash false rv x rc xc := by
  have failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false :=
    bad.imp_right fun parse => by rw [signatureParses, parse]
  obtain ⟨check, rv⟩ := rvParseReject_of_weight weight member ordered selected spent seq pk
    size same failed
  have x := (xParseReject_of_weight weight member ordered selected spent seq pk size
    same failed).2
  rw [check] at rv x
  refine ⟨check, ?_⟩
  unfold LaxFailedPaths
  by_cases h : Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i
  · rw [ite_eq_left h]
    have rc := (RV64.VerifySplitFixture.KeyHash.Lax.rejectSingle_of_weight encode weight member
      ordered selected spent seq pk size same shape last h.1 h.2 bad).2
    have xc : X86.Verify.SequencePool.KeyHash.RejectsSingle encode tx i input coin hash
        signature key method (scriptCheck .none coins i tx) := by
      rcases bad with keyBad | parseBad
      · exact (X86.Verify.SequencePool.KeyHash.rejectSingle_of_weight encode weight member
          ordered selected spent seq pk size same shape last h.1 h.2 (.inl keyBad)).2
      exact (X86.Verify.SequencePool.KeyHash.rejectLaxSingle_of_weight encode weight member
        ordered selected spent seq pk size same shape last h.1 h.2 parseBad).2
    rw [check] at rc xc
    exact SingleRejections.returned ⟨rv, x, rc, xc⟩ shape
  · rw [ite_eq_right h]
    have rc := (RV64.VerifySplitFixture.KeyHash.Lax.rejectRegular_of_weight encode weight member
      ordered selected spent seq pk size same shape last h bad).2
    have xc : X86.Verify.SequencePool.KeyHash.RejectsRegular encode tx i input coin hash
        signature key method (scriptCheck .none coins i tx) := by
      rcases bad with keyBad | parseBad
      · exact (X86.Verify.SequencePool.KeyHash.rejectRegular_of_weight encode weight member
          ordered selected spent seq pk size same shape last h (.inl keyBad)).2
      exact (X86.Verify.SequencePool.KeyHash.rejectLaxRegular_of_weight encode weight member
        ordered selected spent seq pk size same shape last h parseBad).2
    rw [check] at rc xc
    exact RegularRejections.returned ⟨rv, x, rc, xc⟩ shape choices

end BtcLean.Impl.ISA.Spend.KeyHashFixture
