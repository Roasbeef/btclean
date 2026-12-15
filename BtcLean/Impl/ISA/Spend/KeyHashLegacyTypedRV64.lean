import BtcLean.Impl.ISA.RV64.EngineWitnessCloneInfo
import BtcLean.Impl.ISA.Spend.KeyHashLegacyCloneRV64

/-!
  # Typed arrays at the RV64 input loop

  Checked claims:
  * Four linked type descriptors give the sizes used by the allocator.
  * Three independent stack choices reach the first input test with
    the original message and the two allocated tables.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.SpendImages

variable {method : UInt8} {verdict : Bool}

/-- A continuation can use the actual type descriptors of the same reached helper. -/
theorem RVCloneThrough.advance {P Q : Word → State → State → State → Prop}
    (path : RVCloneThrough tx i input hash signature key method verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : hash.length = 20)
    (more : ∀ {ptr t c a}, CloneAt tx.body i method ptr (keyHashCode hash signature.data) t c →
      CloneReserve tx.body.inputs.val.length c a → CloneInfo c.mem →
      P ptr t c a → Q ptr t c a) :
    RVCloneThrough tx i input hash signature key method verdict Q := by
  apply RVHashThrough.advance path
  rintro _ _ _ _ _ entry ⟨eq, v, k, s, t, c, a, cut, call, run, frame, walk, exit, filtered,
    copy, ask, prior⟩
  have fit := copy.tx.limits.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have data := cloneInfo copy.tx.valid fit unlock size (entry.kept.trans (copy.call.kept exit cut))
  exact ⟨eq, v, k, s, t, c, a, cut, call, run, frame, walk, exit, filtered, copy, ask,
    more copy ask data prior⟩

/-- Each private allocator stack choice leads to the input test at index zero. -/
def RVLegacyTyped (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVCloneThrough tx i input hash signature key method verdict fun _ _ c a =>
    CloneInfo c.mem ∧ ∃ space : TxCopy.Buffers permissions tx.body, ∀ first second third,
      ∃ b u v s x y z, CloneLaunch tx.body space first second third c a b u v s x y ∧
        CloneCursor tx.body y z ∧ CloneInput tx.body i c.mem 0 z

/-- The ordinary call uses the mapped descriptors and enters the copy loop
with the measured tables, original input count and exact input array. -/
theorem rvLegacyTyped (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTyped tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply RVCloneThrough.advance (rvLegacyClone bounds ordered selected spent unlock locking
    size same passed last regular) unlock size
  intro ptr t c a entry ask info _
  refine ⟨info, entry.space, ?_⟩
  intro first second third
  obtain ⟨b, u, v, s, x, y, run⟩ := ask.launch entry info.sizes first second third
  obtain ⟨z, cursor⟩ := run.cursor entry
  exact ⟨b, u, v, s, x, y, z, run, cursor, cursor.beginInputs entry run⟩

/-- The typed reservation result holds under block weight and membership. -/
theorem rvLegacyTyped_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTyped tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyTyped (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
