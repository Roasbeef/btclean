import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterHashCaller

/-!
  # RV64 signature operands after the ordinary hash

  The checker sees the local key, the signature without its method
  and all 32 bytes at the result pointer. Reading those actual
  operands gives the independent signature test for the input.

  Checked claims:
  * All admitted writer responses give the expected checker test.
  * One checked return exposes the test and the selected operands.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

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
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}
  {P Q : State → State → Prop}
  {verdict : Bool}

open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize
variable {size : hash.length = 20}
open Core.SequencePool (signatureBuffer headers payload)
variable {ptr address array : Word} {x y z entry : State}


/-- Every returned digest, live key and shortened signature supply
the same test as Script on the selected transaction and coins. -/
theorem reachLegacyAll_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    HashThrough tx i coin input hash signature key size
      (Script.scriptCheck .none coins i tx) (fun _ out =>
        returnedTest out = Script.scriptCheck .none coins i tx) := by
  let _ := caller tx i coin
  apply (reachHash_of_weight weight member ordered selected spent seq pk size same shape
    last).extend
  intro ptr address array r q v entry out call _ post _
  have start := post.resume call size shape (seq.bounds signature (by simp)).2
  exact start.test (method := 1) ordered selected spent seq pk size same shape last

/-- A single execution carries the original calling checker, the
independent digest at its destination and the expected signature test. -/
theorem existsLegacyAll_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    let _ := caller tx i coin
    ∃ ptr address array s t w entry out,
      HashCaller tx i coin hash signature.data key.data ptr address array s t w entry ∧
      SelectedHash tx i coin hash signature.data 1 entry ∧
      MessagePost entry out
        (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i 1) ∧
      CheckerResumed hash signature.data key.data ptr address array t.regs w.regs
        (Script.Sighash.legacy (Spend.keyHashCode hash signature.data) tx i 1) out ∧
      returnedTest out = Script.scriptCheck .none coins i tx := by
  let _ := caller tx i coin
  have run := reachLegacyAll_of_weight weight member ordered selected spent seq pk size
    same shape last
  obtain ⟨ptr, address, array, s, t, w, entry, out, history, origin, _, post, test⟩ :=
    CheckSigThrough.witness (supplied := caller tx i coin) (run.withCaller seq)
  obtain ⟨_, _, _, _, _, call⟩ := history.path
  exact ⟨ptr, address, array, s, t, w, entry, out, history, origin, post,
    post.resume call size shape (seq.bounds signature (by simp)).2, test⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
