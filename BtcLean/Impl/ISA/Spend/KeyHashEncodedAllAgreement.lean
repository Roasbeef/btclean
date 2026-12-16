import BtcLean.Impl.ISA.Spend.KeyHashEncodedAllFour
import BtcLean.Impl.ISA.Spend.KeyHashParsedPair

/-!
  # Four-way SIGHASH_ALL agreement from strict DER

  The independent parser supplies the original fields from the
  signature bytes alone. A value rejected by btcd before signing
  can reach a compact parser and the final ECDSA check in Core.

  Checked claims:
  * Both clients on both ISAs return the same selected-input result.
  * All four reached caller states retain their own result encodings.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (StrictFields Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- Both btcd and both Core public returns agree with the independent
clear-flags result for SIGHASH_ALL on a matching parsed key
and any strict DER signature. Neither scalar is assumed to be valid. -/
theorem agree_all_encoded_four_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : keyParses key.data = true)
    (last : signature.data.getLast? = some 1)
    (strict : Der.isStrict signature.data.dropLast = true) :
    let ok := scriptCheck .none coins i tx
    ∃ a b p q, StrictFields signature.data.dropLast a b p q ∧
      AllEncodedRuns encode sig tx i input coin hash signature key a b p q ok ∧
      AllEncodedReadbacks encode sig tx i input coin hash signature key a b p q ok := by
  obtain ⟨a, b, p, q, pair⟩ := Core.SecpParse.strictFields_of_strict strict
  have shape := parsedShape good
  have runs : AllEncodedRuns encode sig tx i input coin hash signature key a b p q
      (scriptCheck .none coins i tx) :=
    ⟨bothGo_of_weight weight member ordered selected spent seq pk size same last,
      RV64.VerifySplitFixture.KeyHash.Strict.reachAll_of_weight rep weight member ordered
        selected spent seq pk size same shape good last pair,
      X86.Verify.SequencePool.KeyHash.reachFieldsAll_of_weight rep weight member ordered
        selected spent seq pk size same shape good last pair⟩
  exact ⟨a, b, p, q, pair, runs, runs.witness⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
