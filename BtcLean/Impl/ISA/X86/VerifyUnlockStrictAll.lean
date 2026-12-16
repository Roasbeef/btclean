import BtcLean.Impl.ISA.X86.VerifyUnlockStrictVerified
import BtcLean.Impl.ISA.X86.VerifyUnlockStrictResult
import BtcLean.Impl.ISA.X86.VerifyUnlockAllPublic

/-!
  # The x86-64 SIGHASH_ALL public result for all strict scalar values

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

/-- The SIGHASH_ALL trace includes every parser and verifier
response and the public cleanup of the resulting Boolean. -/
def PublicFieldsAll (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (left right : List UInt8) (verdict : Bool) : Prop :=
  let _ := Core.Legacy.caller tx i coin
  ∃ size : hash.length = 20,
    ComparedThrough input.scriptSig.code.val hash sign.data pub.data
      (fun array ptr address _ v u => ∃ t d ctor back call,
        LegacyDecision tx i coin hash sign.data pub.data ptr address array 1 v u t d ∧
        WriterVersion d ctor back call ∧
        ∀ choices : LegacyScratch, (∃ s, writeReply choices.version call = some s) ∧
          ∀ s, writeReply choices.version call = some s → ∃ r y k,
            LegacyAllReturn tx i input coin hash sign.data pub.data size ptr address array choices
              v u t d ctor back call s r y ∧
            returnedTest y = verdict ∧
            StrictChecked encode sig sign.data pub.data left right y k ∧
            AfterPair encode sig pub.data (compactField (keptDigits left right))
              (compactField (keptDigits right left)) y verdict ∧
            (∃ z, StrictTrace encode sig sign.data pub.data left right y k z verdict) ∧
            PublicAfter hash sign.data pub.data ptr address array 1 v u t y verdict true)

/-- For strict fields with any significant widths, the public
SIGHASH_ALL result agrees with the independent input test. -/
theorem reachFieldsAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (pair : StrictFields sign.data.dropLast left right x z) :
    PublicFieldsAll encode sig tx i input coin hash sign pub
      left right (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  refine ⟨size, ?_⟩
  apply (reachLegacyAll_of_weight weight member ordered selected spent seq pk size same
    shape last).extend
  intro array ptr address fresh invoked result v run before u site released
  rintro ⟨t, d, ctor, back, call, decision, entered, replies⟩
  refine ⟨t, d, ctor, back, call, decision, entered, ?_⟩
  intro choices
  obtain ⟨available, all⟩ := replies choices
  refine ⟨available, ?_⟩
  intro s reply
  obtain ⟨r, y, route, agree⟩ := all s reply
  have bound := (seq.bounds sign (by simp)).2
  have resumed := route.resume bound
  obtain ⟨k, checked⟩ := resumed.parseFields size bound shape good pair rep
  have suffix := resumed.afterFields rep size shape pair
  rw [agree] at suffix
  exact ⟨r, y, k, route, agree, checked, suffix, checked.verified suffix,
    resumed.publicAfter site.prior size bound shape _⟩

/-- A strict encoding alone determines both field decompositions
and the SIGHASH_ALL public result for the parsed, matching key. -/
theorem reachEncodedAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (strict : Secp256k1.Der.isStrict sign.data.dropLast = true) :
    ∃ left right x z, StrictFields sign.data.dropLast left right x z ∧
      PublicFieldsAll encode sig tx i input coin hash sign pub
        left right (Script.scriptCheck .none coins i tx) := by
  obtain ⟨a, b, x, z, pair⟩ := strictFields_of_strict strict
  exact ⟨a, b, x, z, pair,
    reachFieldsAll_of_weight rep weight member ordered selected spent seq pk
      size same shape good last pair⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
