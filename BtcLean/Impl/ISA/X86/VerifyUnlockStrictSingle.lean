import BtcLean.Impl.ISA.X86.VerifyUnlockStrictVerified
import BtcLean.Impl.ISA.X86.VerifyUnlockStrictResult
import BtcLean.Impl.ISA.X86.VerifyUnlockPairReach

/-!
  # The x86-64 missing-output SINGLE public result for all strict scalar values

  A parsed matching key and strict DER suffice for this checker path.
  An out-of-range integer clears both scalar values before the
  verifier call. Zero remains distinct from a failed key parse.

  Checked claims:
  * The measured public result agrees with Script for this signing
    path without assuming positive or in-range signature scalars.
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

variable {hash left right : List UInt8} {i x z : Nat}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {coin : Coin} {input : TxIn} {method : UInt8} {block : BtcLean.Block}
  {sign pub : Script.Token} {coins : List Coin}

/-- The missing-output SINGLE trace includes every parser and verifier
response and the public cleanup of the resulting Boolean. -/
def PublicFieldsSingle (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (verdict : Bool) : Prop :=
  let _ := Core.Legacy.caller tx i coin
  ComparedThrough input.scriptSig.code.val hash sign.data pub.data
    (fun array ptr address _ target u => ∃ t d y k,
      LegacyHashReturn tx i coin hash sign.data pub.data ptr address array method target u t d y ∧
      StrictChecked encode sig sign.data pub.data left right y k ∧
      AfterPair encode sig pub.data (compactField (keptDigits left right))
        (compactField (keptDigits right left)) y verdict ∧
      (∃ z, StrictTrace encode sig sign.data pub.data left right y k z verdict) ∧
      PublicAfter hash sign.data pub.data ptr address array method target u t y verdict)

/-- For strict fields with any significant widths, the public
missing-output SINGLE result agrees with the independent input test. -/
theorem reachFieldsSingle_of_weight (rep : Faithful encode sig)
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
    (pair : StrictFields sign.data.dropLast left right x z) :
    PublicFieldsSingle encode sig tx i input coin hash sign pub method
      left right (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacySingle_of_weight weight member ordered selected spent seq pk size
    same shape last single missing).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨t, d, y, route, agreement⟩
  have bound := (seq.bounds sign (by simp)).2
  obtain ⟨k, ran⟩ := route.parseFields size bound shape good pair rep
  have suffix := route.afterFields rep size shape pair
  rw [agreement] at suffix
  exact ⟨t, d, y, k, route, ran, suffix, ran.verified suffix,
    route.publicAfter site.prior size bound shape _⟩

/-- A strict encoding alone determines both field decompositions
and the missing-output SINGLE public result for the parsed, matching key. -/
theorem reachEncodedSingle_of_weight (rep : Faithful encode sig)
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
    (strict : Secp256k1.Der.isStrict sign.data.dropLast = true) :
    ∃ left right x z, StrictFields sign.data.dropLast left right x z ∧
      PublicFieldsSingle encode sig tx i input coin hash sign pub method
        left right (Script.scriptCheck .none coins i tx) := by
  obtain ⟨a, b, x, z, pair⟩ := strictFields_of_strict strict
  exact ⟨a, b, x, z, pair,
    reachFieldsSingle_of_weight rep weight member ordered selected spent seq pk
      size same shape good last single missing pair⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
