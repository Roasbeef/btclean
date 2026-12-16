import BtcLean.Impl.ISA.X86.VerifyUnlockShortPublic
import BtcLean.Impl.ISA.X86.EvalPubKeyTinyCopy

/-!
  # The x86-64 public return for any fitting short DER pair

  The checked parser now handles every significant width in a
  compact slot. The original DER and the independently measured
  method continue to determine the Script verdict.

  Checked claims:
  * For either linked hash route, all admissible responses give
    the selected matching spend's independent verdict.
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

/-- The checked method-one caller returns the independent Script
verdict for any fitting short-form pair and admitted response. -/
theorem reachPublicShortAll_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some 1)
    (pair : ShortPair sign.data.dropLast left right x z)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    PublicAll encode sig tx i input coin hash sign pub
      (compactField left) (compactField right)
      (Script.scriptCheck .none coins i tx) := by
  exact reachShortCopyAll_of_weight rep weight member ordered selected spent seq pk
    size same shape good last pair (CopiesSlot.all true pair.left)
    (CopiesSlot.all false pair.right) lo hi

/-- The checked missing-output SINGLE caller returns the independent Script
verdict for any fitting short-form pair and admitted response. -/
theorem reachPublicShortSingle_of_weight (rep : Faithful encode sig)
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
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    PublicSingle encode sig tx i input coin hash sign pub method
      (compactField left) (compactField right)
      (Script.scriptCheck .none coins i tx) := by
  exact reachShortCopySingle_of_weight rep weight member ordered selected spent seq pk
    size same shape good last single missing pair (CopiesSlot.all true pair.left)
    (CopiesSlot.all false pair.right) lo hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
