import SailVerifyKeyHashResultTrace

/-!
  # A paired result from the weighted selected input

  Checked claims:
  * The missing-output case with two full-width signature
    fields reaches the paired interpreter with the Script verdict.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open Core.SecpParse (Pair32 Faithful)
open BtcLean.Secp256k1

variable {hash signature key left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}
  {ptr address array : Word} {s t u v w x p n o z : State}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {sign pub : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {next : Word → Word → Word → State → Prop}

/-- All admissible responses for an in-range full-width pair
return the independent verdict under a faithful representation.
The original public exit remains attached to the result state. -/
theorem resultCall (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sign, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (good : Spend.keyParses pub.data = true)
    (last : sign.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i)
    (pair : Pair32 sign.data.dropLast left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    let supplied := caller tx i coin
    ThroughResult encode sig tx i input coin hash sign pub method left right
      (Script.scriptCheck .none coins i tx) fun ptr address array z =>
        ∃ final, @PairExit supplied hash sign.data pub.data ptr address array
          (Script.scriptCheck .none coins i tx) z final := by
  have original := reachVerifiedPair_of_weight rep weight member ordered selected spent
    seq pk size same shape good last single missing pair first second lo hi
  exact throughResult size (original.toPublic seq size)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.resultCall

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
