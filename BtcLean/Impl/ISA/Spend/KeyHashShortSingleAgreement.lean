import BtcLean.Impl.ISA.Spend.KeyHashShortSingleFour
import BtcLean.Impl.ISA.Spend.KeyHashShortFields
import BtcLean.Impl.ISA.Spend.KeyHashParsedPair

/-!
  # Agreement for missing-output SINGLE with strict DER

  The DER parser supplies the two significant fields and zero
  counts. Every public path uses the same selected input, ordered
  spent coins, complete signature and key.

  Checked claims:
  * Both implementations agree with Script for both verification outcomes.
  * Strict DER and successful parsing suffice to derive the field bounds.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (ShortPair Faithful compactField)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- For a matching parsed key and two nonzero in-range short-form
fields, all four public paths give the independent clear-flags
verdict on the missing-output SINGLE path. -/
theorem agree_single_short_four_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : keyParses key.data = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (pair : ShortPair signature.data.dropLast left right p q)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    let ok := scriptCheck .none coins i tx
    SingleShortRuns encode sig tx i input coin hash signature key method left right p q ok ∧
      SingleShortReadbacks encode sig tx i input coin hash signature key method
        left right p q ok := by
  have shape := parsedShape good
  have passed := And.intro good (parsedShortFields pair lo hi)
  have runs : SingleShortRuns encode sig tx i input coin hash signature key method left right p q
      (scriptCheck .none coins i tx) :=
    ⟨rvLegacyExecute_of_weight weight member ordered selected spent seq pk size same
        passed last single missing,
      xLegacyExecute_of_weight weight member ordered selected spent seq pk size same
        passed last single missing,
      RV64.VerifySplitFixture.KeyHash.Short.reachSingle_of_weight rep weight member ordered
        selected spent seq pk size same shape good last single missing pair lo hi,
      X86.Verify.SequencePool.KeyHash.reachPublicShortSingle_of_weight rep weight member ordered
        selected spent seq pk size same shape good last single missing pair lo hi⟩
  exact ⟨runs, runs.witness good⟩

/-- When strict DER parses, no field widths or padding counts
are needed to obtain the four public results for missing-output SINGLE. -/
theorem agree_single_strict_four_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : keyParses key.data = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (strict : Der.isStrict signature.data.dropLast = true)
    (passed : signatureParses signature.data.dropLast = true) :
    let ok := scriptCheck .none coins i tx
    ∃ a b p q, ShortPair signature.data.dropLast a b p q ∧
      SingleShortRuns encode sig tx i input coin hash signature key method a b p q ok ∧
      SingleShortReadbacks encode sig tx i input coin hash signature key method a b p q ok := by
  obtain ⟨a, b, p, q, pair, lo, hi⟩ := shortPair_of_strict strict passed
  exact ⟨a, b, p, q, pair, agree_single_short_four_of_weight rep weight member ordered selected
    spent seq pk size same good last single missing pair lo hi⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
