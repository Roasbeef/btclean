import BtcLean.Impl.ISA.Spend.KeyHashRejectRV64
import BtcLean.Impl.ISA.Spend.KeyHashRejectX86
import BtcLean.Impl.ISA.RV64.VerifyKeyHashReject
import BtcLean.Impl.ISA.X86.VerifyUnlockReject

/-!
  # A mismatching P2PKH key rejects across four binaries

  The same selected input and spent output determine all four calls.
  Neither interpreter needs to inspect the signature when EQUALVERIFY
  fails. The btcd fixtures quantify over the hash scratch memories.
  The Core fixtures quantify over all admitted comparison replies.

  Checked claims:
  * All four callers return the false verdict computed by scriptCheck.
  * The weight limit supplies the input bound for the btcd fixtures.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin}

/-- Both btcd Execute calls and both Core VerifyScript calls return
the specified verdict under the respective linked fixture contracts. -/
def Rejections (i count : Nat) (sig hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  RVRejects i count sig hash signature key verdict ∧
  XRejects i count sig hash signature key verdict ∧
  RV64.VerifySplitFixture.KeyHash.Rejects sig hash signature.data key.data verdict ∧
  X86.Verify.SequencePool.KeyHash.Rejects sig hash signature.data key.data verdict

/-- With two nonempty unlocking pushes and a mismatching twenty-byte
commitment, the four returns agree with scriptCheck on the selected input. -/
theorem reject_four (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    scriptCheck .none coins i tx = false ∧
      Rejections i tx.body.inputs.val.length input.scriptSig.code.val hash signature key
        (scriptCheck .none coins i tx) := by
  obtain ⟨check, rv⟩ := rvReject fit ordered selected spent seq pk size different
  exact ⟨check, rv, (xReject fit ordered selected spent seq pk size different).2,
    (RV64.VerifySplitFixture.KeyHash.reject ordered selected spent seq pk size different).2,
    (X86.Verify.SequencePool.KeyHash.reject ordered selected spent seq pk size different).2⟩

/-- Every selected input with this mismatch in a weight-bounded block
produces four matching rejections under the same clear flags. -/
theorem reject_four_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash) :
    scriptCheck .none coins i tx = false ∧
      Rejections i tx.body.inputs.val.length input.scriptSig.code.val hash signature key
        (scriptCheck .none coins i tx) :=
  reject_four (SequenceFixture.count_of_weight weight member) ordered
    selected spent seq pk size different

end BtcLean.Impl.ISA.Spend.KeyHashFixture
