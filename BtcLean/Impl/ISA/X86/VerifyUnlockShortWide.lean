import BtcLean.Impl.ISA.X86.VerifyUnlockShortPublic

/-!
  # The x86-64 public verdict for two variable-width word copies

  The two significant fields may each contain eight through 32
  bytes, with independent initial zero counts. The corresponding
  compact fields have exactly 32 bytes each.

  Checked claims:
  * Both linked hash returns feed the checked verifier and public
    cleanup for either outcome of the independent signature test.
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

/-- Each checked eight-byte copy has both outer stores and skips the
aligned word loop. The sites agree on the resulting compact field. -/
theorem eightByteSlots {a : List UInt8} (size : a.length = 8) :
    CopiesSlot true a ∧ CopiesSlot false a ∧
      slotAt true (a.length - firstWidth a.length) 0 = 750 ∧
      slotAt false (a.length - firstWidth a.length) 0 = 848 := by
  refine ⟨CopiesSlot.largeLeft (by omega) (by omega),
    CopiesSlot.largeRight (by omega) (by omega), ?_⟩
  rw [size]
  decide +kernel

/-- Both checked variable-width copies lead to the ordinary
method-one public verdict on significant parts of eight through 32 bytes. -/
theorem reachWideAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (pair : ShortPair sign.data.dropLast left right x z)
    (first : 8 ≤ left.length) (second : 8 ≤ right.length)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    PublicAll encode sig tx i input coin hash sign pub
      (compactField left) (compactField right)
      (Script.scriptCheck .none coins i tx) := by
  exact reachShortCopyAll_of_weight rep weight member ordered selected spent seq pk
    size same shape good last pair (CopiesSlot.largeLeft first pair.left.2)
    (CopiesSlot.largeRight second pair.right.2) lo hi

/-- Both checked variable-width copies lead to the missing-output
SINGLE public verdict on significant parts of eight through 32 bytes. -/
theorem reachWideSingle_of_weight (rep : Faithful encode sig)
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
    (first : 8 ≤ left.length) (second : 8 ≤ right.length)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    PublicSingle encode sig tx i input coin hash sign pub method
      (compactField left) (compactField right)
      (Script.scriptCheck .none coins i tx) := by
  exact reachShortCopySingle_of_weight rep weight member ordered selected spent seq pk
    size same shape good last single missing pair (CopiesSlot.largeLeft first pair.left.2)
    (CopiesSlot.largeRight second pair.right.2) lo hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
