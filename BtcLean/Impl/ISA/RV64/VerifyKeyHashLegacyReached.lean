import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyResume
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedReach

/-!
  # RV64 Core from matching P2PKH to a returned legacy digest

  The input and coin select a single loaded caller. The hash return
  continues exactly the earlier CHECKSIG execution. The signature
  test below reads the returned digest and both live operands.
  Execution of the subsequent ECDSA call remains a separate step.

  Checked claims:
  * Every matching missing-output SINGLE case reaches a checked hash return.
  * The expected check on the returned operands equals the Script verdict.
  * The concrete allocator and copy services admit this execution.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Core.Legacy (caller)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}

set_option maxRecDepth 32768

/-- The reached checker call continues through the decoded hash return
and its three local signature operands give the stated test. -/
def SingleReturned (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (method : UInt8) (verdict : Bool) (ptr address array : Word) (s : State) : Prop :=
  let _ := caller tx i coin
  let digest := Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32
  ∃ (t w u v entry out : State), signature.getLast? = some method ∧
    AtChecker hash signature key ptr address array s t w ∧
    CheckerAllocated hash signature key ptr address array t.regs w u ∧
    CheckerTransferred hash signature key ptr address array t.regs w.regs u v ∧
    AtSignatureHash hash signature key ptr address array t.regs w.regs method v entry ∧
    SinglePath tx.body i method entry out ∧ HashPost entry out digest ∧
    CheckerResumed hash signature key ptr address array t.regs w.regs digest out ∧
    returnedTest out = verdict

/-- A matching input with a recognized key shape, SINGLE and no
corresponding output reaches the hash return with a signature test
equal to the independent verdict for this input and coin. -/
theorem reachSingle_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i) :
    CheckSigThrough (supplied := caller tx i coin) input.scriptSig.code.val hash
      signature.data key.data
      (SingleReturned tx i coin hash signature.data key.data method
        (Script.scriptCheck .none coins i tx)) := by
  let supplied := caller tx i coin
  apply (reachSelected_of_weight weight member ordered selected spent seq pk size same shape).extend
  rintro ptr address array s _ ⟨actual, t, w, u, v, entry, atEnd, checker, grant, copied, call, _⟩
  have eq := Option.some.inj (atEnd.symm.trans last)
  subst actual
  obtain ⟨out, path, post⟩ :=
    call.single (Spend.TxLimits.of_weight weight member) selected size single missing
  have resumed := post.resume call size shape (seq.bounds signature (by simp)).2
  exact ⟨t, w, u, v, entry, out, last, checker, grant, copied, call, path, post, resumed,
    resumed.test ordered selected spent seq pk size same shape last⟩

/-- The concrete service responses yield at least one execution with
the same checked hash return and post-return test. -/
theorem existsSingle_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i) :
    ∃ ptr address array s, SingleReturned tx i coin hash signature.data key.data method
      (Script.scriptCheck .none coins i tx) ptr address array s :=
  CheckSigThrough.witness (supplied := caller tx i coin)
    (reachSingle_of_weight weight member ordered selected spent seq pk size same shape last
      single missing)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
