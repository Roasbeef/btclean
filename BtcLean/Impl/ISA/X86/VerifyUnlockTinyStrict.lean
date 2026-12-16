import BtcLean.Impl.ISA.X86.VerifyUnlockTinyPublic
import BtcLean.Impl.ISA.Spend.KeyHashShortFields

/-!
  # Strict DER as a sufficient condition for both x86 callers

  The strict parser supplies the short-form lengths and payloads.
  The independent signature parser supplies the scalar bounds.

  Checked claims:
  * Neither caller needs externally supplied offsets, significant
    bytes, padding counts or bounds in the strict case.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash : List UInt8} {i : Nat}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {coin : Coin} {input : TxIn} {method : UInt8} {block : BtcLean.Block}
  {sign pub : Script.Token} {coins : List Coin}

/-- A strict, successfully parsed signature supplies the significant fields
for every checked method-one public return. -/
theorem reachStrictAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (strict : Secp256k1.Der.isStrict sign.data.dropLast = true)
    (parsed : Spend.signatureParses sign.data.dropLast = true) :
    ∃ left right x z, ShortPair sign.data.dropLast left right x z ∧
      natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder ∧
      PublicAll encode sig tx i input coin hash sign pub
        (compactField left) (compactField right)
        (Script.scriptCheck .none coins i tx) := by
  obtain ⟨a, b, x, z, pair, lo, hi⟩ := Spend.KeyHashFixture.shortPair_of_strict strict parsed
  exact ⟨a, b, x, z, pair, lo, hi, reachPublicShortAll_of_weight rep weight member ordered
    selected spent seq pk size same shape good last pair lo hi⟩

/-- A strict, successfully parsed signature supplies the significant fields
for every checked missing-output SINGLE public return. -/
theorem reachStrictSingle_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i)
    (strict : Secp256k1.Der.isStrict sign.data.dropLast = true)
    (parsed : Spend.signatureParses sign.data.dropLast = true) :
    ∃ left right x z, ShortPair sign.data.dropLast left right x z ∧
      natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder ∧
      PublicSingle encode sig tx i input coin hash sign pub method
        (compactField left) (compactField right)
        (Script.scriptCheck .none coins i tx) := by
  obtain ⟨a, b, x, z, pair, lo, hi⟩ := Spend.KeyHashFixture.shortPair_of_strict strict parsed
  exact ⟨a, b, x, z, pair, lo, hi, reachPublicShortSingle_of_weight rep weight member ordered
    selected spent seq pk size same shape good last single missing pair lo hi⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
