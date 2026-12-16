import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerHashReach
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedLocal

/-!
  # RV64 VerifyScript reaches the selected legacy hash entry

  Select the caller before entering VerifyScript. The continuation
  keeps the checker invocation, allocation and copy paths. At its end
  the expected signature test is read from the local key, signature,
  checker, script and mode, all in the same state.

  Checked claims:
  * A matching P2PKH pair with a supported key shape supplies the hash
    arguments and expected local test without a checker hypothesis.
  * The continuation has a witness for each such selected input.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Core.Legacy (caller)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8}

set_option maxRecDepth 32768

/-- From CHECKSIG the checker allocates and fills its local operands,
then reaches the selected call with the expected signature test. -/
def SelectedCall (tx : Tx) (i : Nat) (coin : Coin) (hash signature key : List UInt8)
    (verdict : Bool) (ptr address array : Word) (s : State) : Prop :=
  let _ := caller tx i coin
  ∃ (method : UInt8) (t w u v out : State), signature.getLast? = some method ∧
    AtChecker hash signature key ptr address array s t w ∧
    CheckerAllocated hash signature key ptr address array t.regs w u ∧
    CheckerTransferred hash signature key ptr address array t.regs w.regs u v ∧
    AtSignatureHash hash signature key ptr address array t.regs w.regs method v out ∧
    SelectedHash tx i coin hash signature method out ∧ localTest out = verdict

/-- For a matching two-push input and supported key shape, the checked
path from the loaded caller reaches the selected legacy hash entry.
The expected test from that state is the clear-flags Script verdict. -/
theorem reachSelected_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) :
    CheckSigThrough (supplied := caller tx i coin) input.scriptSig.code.val hash
      signature.data key.data
      (SelectedCall tx i coin hash signature.data key.data
        (Script.scriptCheck .none coins i tx)) := by
  let supplied := caller tx i coin
  obtain ⟨method, last, _⟩ := Spend.scriptCheck_keyHashCode ordered selected spent seq pk size
  apply (reachSignatureHash seq pk size same shape last).extend
  rintro ptr address array s _ ⟨t, w, u, v, out, checker, allocated, copied, call⟩
  exact ⟨method, t, w, u, v, out, last, checker, allocated, copied, call,
    call.selected (Spend.TxLimits.of_weight weight member) selected size,
    call.local_of_weight weight member ordered selected spent seq pk size same shape last⟩

/-- The service contracts admit a run to the selected call with the
expected test on the actual local operands. -/
theorem existsSelected_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) :
    ∃ ptr address array s, SelectedCall tx i coin hash signature.data key.data
      (Script.scriptCheck .none coins i tx) ptr address array s :=
  CheckSigThrough.witness (supplied := caller tx i coin)
    (reachSelected_of_weight weight member ordered selected spent seq pk size same shape)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
