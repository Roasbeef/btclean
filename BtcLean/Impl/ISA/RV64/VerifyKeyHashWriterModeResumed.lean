import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeHashCaller

/-!
  # The returned regular digest supplies the checker test

  The result pointer and copied signature prefix remain in the
  same reached frame and refer to the same original key.

  Checked claims:
  * Every admitted hash return yields the independent test.
  * A reached checker retains all three measured arguments.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)
variable {tx : Tx} {coin : Coin} {input : TxIn} {token key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {size : hash.length = 20} {verdict : Bool}
  {P Q : State → State → Prop}
open Core.Legacy (outputCount)
open Core.SequencePool (signatureBuffer headers payload)
variable {ptr address array : Word} {x y z : State}

/-- Every returned digest, live key and shortened token supply
the same test as Script on the selected transaction and coins. -/
theorem reachLegacy_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    HashThrough tx i coin input hash token key method size
      (Script.scriptCheck .none coins i tx) (fun _ out =>
        returnedTest out = Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  apply (reachHash_of_weight weight member ordered selected spent seq pk size same shape
    last regular).extend
  intro ptr address array r q v entry out call _ post _
  have start := post.resume call size shape (seq.bounds token (by simp)).2
  exact start.test (method := method) ordered selected spent seq pk size same shape last

/-- A single execution carries the original calling checker, the
independent digest at its destination and the expected token test. -/
theorem existsLegacy_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [token, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : token.data.getLast? = some method)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let _ := caller tx i coin
    ∃ ptr address array s t w entry out,
      HashCaller tx i coin hash token.data key.data method ptr address array s t w entry ∧
      SelectedHash tx i coin hash token.data method entry ∧
      MessagePost entry out
        (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32) ∧
      CheckerResumed hash token.data key.data ptr address array t.regs w.regs
        (Script.Sighash.legacy (Spend.keyHashCode hash token.data) tx i method.toUInt32) out ∧
      returnedTest out = Script.scriptCheck .none coins i tx := by
  let _ := caller tx i coin
  have run := reachLegacy_of_weight weight member ordered selected spent seq pk size
    same shape last regular
  obtain ⟨ptr, address, array, s, t, w, entry, out, history, origin, _, post, test⟩ :=
    CheckSigThrough.witness (supplied := caller tx i coin) (run.withCaller seq)
  obtain ⟨_, _, _, _, _, call⟩ := history.path
  exact ⟨ptr, address, array, s, t, w, entry, out, history, origin, post,
    post.resume call size shape (seq.bounds token (by simp)).2, test⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
