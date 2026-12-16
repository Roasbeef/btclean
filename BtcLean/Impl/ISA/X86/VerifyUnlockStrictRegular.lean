import BtcLean.Impl.ISA.X86.VerifyUnlockModeDigestReach
import BtcLean.Impl.ISA.X86.VerifyUnlockStrictAll

/-!
  # The regular x86-64 public result for strict DER

  The restored checker uses the original matching key, parsed
  scalars and measured signing digest. All scratch choices stay
  independent of the ordered coin list.

  Checked claims:
  * Each regular method gives the same public result as Script.
  * Strict DER provides the required field decomposition.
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

/-- The regular trace includes every parser and verifier
response and the public cleanup of the resulting Boolean. -/
def PublicFieldsRegular (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (verdict : Bool) : Prop :=
  let _ := Core.Legacy.caller tx i coin
  tx.body.inputs.val[i]? = some input ∧ ∃ size : hash.length = 20,
    ComparedThrough input.scriptSig.code.val hash sign.data pub.data
      (fun array ptr address _ v u => ∃ t d ctor back call,
        LegacyDecision tx i coin hash sign.data pub.data ptr address array method v u t d ∧
        ModeVersion method d ctor back call ∧
        ∀ choices : LegacyScratch, (∃ s, writeReply choices.version call = some s) ∧
          ∀ s, writeReply choices.version call = some s → ∃ r y k,
            LegacyRegularReturn tx i coin hash sign.data pub.data method size ptr address array
              choices v u t d ctor back call s r y ∧
            returnedTest y = verdict ∧
            StrictChecked encode sig sign.data pub.data left right y k ∧
            AfterPair encode sig pub.data (compactField (keptDigits left right))
              (compactField (keptDigits right left)) y verdict ∧
            (∃ z, StrictTrace encode sig sign.data pub.data left right y k z verdict) ∧
            PublicAfter hash sign.data pub.data ptr address array method v u t y verdict true)

/-- For strict fields with any significant widths, the public
regular result agrees with the independent input test. -/
theorem reachFieldsRegular_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (pair : StrictFields sign.data.dropLast left right x z) :
    PublicFieldsRegular encode sig tx i input coin hash sign pub method
      left right (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  refine ⟨selected, size, ?_⟩
  apply (reachLegacyRegular_of_weight weight member ordered selected spent seq pk size same
    shape last regular).extend
  intro array ptr address fresh invoked result v run before u site released
  rintro ⟨t, d, ctor, back, call, decision, entered, replies⟩
  refine ⟨t, d, ctor, back, call, decision, entered, ?_⟩
  intro choices
  obtain ⟨available, all⟩ := replies choices
  refine ⟨available, ?_⟩
  intro s reply
  obtain ⟨r, y, route, agree⟩ := all s reply
  have bound := (seq.bounds sign (by simp)).2
  have resumed := route.resume
  obtain ⟨k, checked⟩ := resumed.parseFields size bound shape good pair rep
  have suffix := resumed.afterFields rep size shape pair
  rw [agree] at suffix
  exact ⟨r, y, k, route, agree, checked, suffix, checked.verified suffix,
    resumed.publicAfter site.prior size bound shape _⟩

/-- A strict encoding alone determines both field decompositions
and the regular public result for the parsed, matching key. -/
theorem reachEncodedRegular_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (strict : Secp256k1.Der.isStrict sign.data.dropLast = true) :
    ∃ left right x z, StrictFields sign.data.dropLast left right x z ∧
      PublicFieldsRegular encode sig tx i input coin hash sign pub method
        left right (Script.scriptCheck .none coins i tx) := by
  obtain ⟨a, b, x, z, pair⟩ := strictFields_of_strict strict
  exact ⟨a, b, x, z, pair,
    reachFieldsRegular_of_weight rep weight member ordered selected spent seq pk
      size same shape good last regular pair⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
