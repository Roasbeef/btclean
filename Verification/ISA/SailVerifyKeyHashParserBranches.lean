import SailVerifyKeyHashParserExceptional

/-!
  # The paired checker on every hash-type byte

  Checked claims:
  * The selected index and actual terminal byte determine
    the ordinary or exceptional path, both preserving the
    exact original service choices and caller.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

open BtcLean.Secp256k1
open Tokenizer (word)

set_option maxRecDepth 65536

open Core.Legacy (caller)
open Core.SequencePool (headers payload)
open BtcLean.Secp256k1
open Core.SecpParse (LaxFields Faithful)
open VerifySplitFixture.KeyHash.LegacyWriter
open Script.Sighash (isSingle)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8} {token key : Script.Token}
  {hash signature bytes left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool} {pad skip : Nat}
  {ptr address array : Word} {s t w x a v p n o z final entry : State}
  {size : hash.length = 20}

/-- A post-hash proof can use the matched key, signature, operand
array, helper, checker and the current returned state. -/
abbrev Next := Word → Word → Word → State → State → State → Prop

/-- Every selected signing response enters the same continuation
on the original caller, using the exceptional path exactly for a
SINGLE input without a corresponding output. -/
def Through (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn) (hash : List UInt8)
    (token key : Script.Token) (method : UInt8) (ok : Bool) (next : Next) : Prop :=
  let supplied := caller tx i coin
  if isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    @ThroughHandler supplied input.scriptSig.code.val hash token.data key.data
      fun ptr address array s => ∃ t w x,
        SingleCall tx i coin hash token.data key.data method ok ptr address array s t w x ∧
        next ptr address array t w x
  else ∃ size : hash.length = 20,
    Writer.ThroughHash tx i coin input hash token key method size ok
      fun ptr address array _ t w _ x => next ptr address array t w x

variable {next : Next}

/-- Either signing route supplies the paired checker and exact
public cleanup rule at this digest, before parser assumptions. -/
theorem branches
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (step : ∀ {ptr address array t w x},
      Ready tx i coin hash token.data key.data method (Script.scriptCheck .none coins i tx)
        ptr address array t w x → next ptr address array t w x) :
    Through tx i coin input hash token key method (Script.scriptCheck .none coins i tx) next := by
  let supplied := caller tx i coin
  obtain ⟨pos, bound⟩ := seq.bounds token (by simp)
  unfold Through
  dsimp only
  split <;> rename_i arm
  · have path := reachSingle_of_weight weight member ordered selected spent seq pk size
      same shape last arm.1 arm.2
    apply (liftHandler size (preparedSingle seq path)).extend
    rintro ptr address array _ s here ⟨t, w, x, call, arr, space⟩
    have checkedCall := pairedSingle here.2.2.2 call
    exact ⟨t, w, x, checkedCall, step (singleReady checkedCall size pos bound arr space)⟩
  refine ⟨size, ?_⟩
  apply Writer.resume weight member ordered selected spent seq pk size same shape last arm
  intro ptr address array s t w entry x origin result
  exact step (regularReady origin result size shape pos bound)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser.branches

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Parser
