import SailVerifyKeyHashHashSite
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedReach

/-!
  # The paired selected call for any legacy method

  Checked claims:
  * The last signature byte, chosen transaction input and
    original spent output meet at the measured hash entry.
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

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {sig pub : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {hash signature key : List UInt8} {ptr address array : Word} {verdict : Bool}
  {s t w x : State}

/-- A weighted input with a matching pushed key reaches the selected
hash entry through the paired handler, checker and operand copies.
The expected local test agrees with the independent Script result. -/
theorem reachSelected
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) :
    @ThroughHandler (caller tx i coin) input.scriptSig.code.val hash sig.data pub.data
      fun ptr address array z =>
        ∃ (tag : UInt8) (a b c u v : State), sig.data.getLast? = some tag ∧
          @HashSite (caller tx i coin) hash sig.data pub.data tag ptr address array z a b c u v ∧
          SelectedHash tx i coin hash sig.data tag v ∧
          localTest v = Script.scriptCheck .none coins i tx := by
  let supplied := caller tx i coin
  have run := reachSelected_of_weight weight member ordered selected spent seq pk size same shape
  apply (liftHandler size run).extend
  rintro ptr address array s z here ⟨tag, a, b, c, u, v, last, check, alloc, copy, call, rest⟩
  exact ⟨tag, a, b, c, u, v, last, hashSite here.2.2.2 check alloc copy call, rest⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.reachSelected

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
