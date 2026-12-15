import BtcLean.Impl.ISA.Spend.KeyHashFailedParseRV64
import BtcLean.Impl.ISA.Spend.KeyHashFailedParseX86
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBadShape
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerVerdict

/-!
  # Four public rejections after a successful key-hash comparison

  Both btcd paths reject a failed public-key parse. Both Core paths
  finish the locking program with a false item and reject it in
  VerifyScript. Each return concerns the same selected input, coin
  and exact pair of nonempty unlocking pushes with flags clear.

  Checked claims:
  * An invalid key tag or length implies four false returns even
    when HASH160 matches the commitment.
  * Block weight supplies the transaction layout bounds.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {hash : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin}

/-- Both btcd and both Core executions reach their public returns
with the stated verdict after the matching key fails its shape test. -/
def BadShapeRejections (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  let sig := input.scriptSig.code.val
  RVParseRejects tx i input hash signature key verdict ∧
  XParseRejects tx i input hash signature key verdict ∧
  RV64.VerifySplitFixture.KeyHash.BadShapeRejects sig hash signature.data key.data verdict ∧
  X86.Verify.SequencePool.KeyHash.BadShapeRejects sig hash signature.data key.data verdict

/-- A matching key with an invalid tag or length makes the same
selected Script check and all four linked executions return false. -/
theorem reject_bad_shape_four (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ HasKeyShape key.data) :
    scriptCheck .none coins i tx = false ∧
      BadShapeRejections tx i input hash signature key (scriptCheck .none coins i tx) := by
  have failed := keyParses_of_bad_shape bad
  obtain ⟨check, rv⟩ := rvParseReject bounds ordered selected spent seq pk size same (.inl failed)
  exact ⟨check, rv, (xParseReject bounds ordered selected spent seq pk size same (.inl failed)).2,
    (RV64.VerifySplitFixture.KeyHash.rejectBadShape ordered selected spent seq pk size same bad).2,
    (X86.Verify.SequencePool.KeyHash.rejectBadShape ordered selected spent seq pk size same bad).2⟩

/-- In a block within the weight limit, every selected input with
a matching malformed key yields the same four rejections. -/
theorem reject_bad_shape_four_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ HasKeyShape key.data) :
    scriptCheck .none coins i tx = false ∧
      BadShapeRejections tx i input hash signature key (scriptCheck .none coins i tx) :=
  reject_bad_shape_four (TxLimits.of_weight weight member) ordered selected spent seq pk size
    same bad

end BtcLean.Impl.ISA.Spend.KeyHashFixture
