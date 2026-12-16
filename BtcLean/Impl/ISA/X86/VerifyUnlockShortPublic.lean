import BtcLean.Impl.ISA.X86.VerifyUnlockShortTrace
import BtcLean.Impl.ISA.X86.VerifyUnlockShortResult
import BtcLean.Impl.ISA.X86.VerifyUnlockAllPublic
import BtcLean.Impl.ISA.X86.VerifyUnlockPairReach

/-!
  # The short DER public return after either legacy signing path

  The two paths reach the verifier with different hash results.
  In both cases the caller uses the exact local signature bytes,
  the measured compact fields and the same final checker return.

  Checked claims:
  * The common public predicates follow from the two checked field
    copies, with all original service reply choices retained.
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

/-- Given the two checked copy paths, every admitted response to the
ordinary SIGHASH_ALL path gives the public Script verdict. -/
theorem reachShortCopyAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (pair : ShortPair sign.data.dropLast left right x z)
    (first : CopiesSlot true left) (second : CopiesSlot false right)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    PublicAll encode sig tx i input coin hash sign pub
      (compactField left) (compactField right) (Script.scriptCheck .none coins i tx) := by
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
  obtain ⟨k, checked⟩ := resumed.parseShort size bound shape good pair first second lo hi rep
  have suffix := resumed.afterShort rep size shape pair
  rw [agree] at suffix
  exact ⟨r, y, k, route, agree, checked, suffix, checked.verified suffix,
    resumed.publicAfter site.prior size bound shape _⟩

/-- Given the two checked copy paths, every admitted response to the
missing-output SINGLE path gives the public Script verdict. -/
theorem reachShortCopySingle_of_weight (rep : Faithful encode sig)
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
    (pair : ShortPair sign.data.dropLast left right x z)
    (first : CopiesSlot true left) (second : CopiesSlot false right)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    PublicSingle encode sig tx i input coin hash sign pub method
      (compactField left) (compactField right) (Script.scriptCheck .none coins i tx) := by
  let _ := Core.Legacy.caller tx i coin
  apply (reachLegacySingle_of_weight weight member ordered selected spent seq pk size
    same shape last single missing).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨t, d, y, route, agreement⟩
  have bound := (seq.bounds sign (by simp)).2
  obtain ⟨k, ran⟩ := route.parseShort size bound shape good pair first second lo hi rep
  have suffix := route.afterShort rep size shape pair
  rw [agreement] at suffix
  exact ⟨t, d, y, k, route, ran, suffix, ran.verified suffix,
    route.publicAfter site.prior size bound shape _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
