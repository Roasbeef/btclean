import BtcLean.Impl.ISA.RV64.EngineWitnessCloneProgress
import BtcLean.Impl.ISA.Spend.KeyHashLegacyTypedRV64

/-!
  # The complete input copy on the regular RV64 signing path

  Checked claims:
  * The linked loop copies every original input and publishes its pointer
    before testing for another row.
  * The output record allocation is made only after this loop finishes.
    Its reply preserves every input row and the original transaction.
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

/-- After the terminal input test, the checked fourth request and its
typed reply preserve all input rows and the local transaction header. -/
def RVInputThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → Prop) : Prop :=
  RVCloneThrough tx i input hash signature key method verdict fun ptr _ c a =>
    CloneInfo c.mem ∧ ∃ space : TxCopy.Buffers permissions tx.body, ∀ first second third fourth,
      ∃ b u v s x y z w d e, CloneLaunch tx.body space first second third c a b u v s x y ∧
        CloneCursor tx.body y z ∧ CloneInput tx.body i c.mem 0 z ∧
        RV64.CheckedTrace space.inputs.grant z w ∧
        CloneInput tx.body i c.mem tx.body.inputs.val.length w 0 ∧
        CloneOutputs tx.body space fourth w d e ∧ CloneFrame c.mem e.mem ∧
        CloneLocal tx.body e.mem ∧
        TxCopy.Prefix c.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
          tx.body.inputs.val.length e.mem ∧ next ptr c e

/-- The unedited inputs can begin the signing pass with the actual script length. -/
def RVLegacyInputs (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVInputThrough tx i input hash signature key method verdict fun ptr _ e =>
    TxCopy.InputPass e.mem tx.body i ptr (keyHashCode hash signature.data).length 0 0

/-- Every input is copied in order and retains its original fields through
the output array grant, for every choice of the four private stacks. -/
theorem rvLegacyInputs (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputs tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold RVLegacyInputs RVInputThrough
  apply RVCloneThrough.advance (rvLegacyTyped bounds ordered selected spent unlock locking
    size same passed last regular) unlock size
  rintro ptr t c a entry _ _ ⟨info, space, before⟩
  refine ⟨info, space, ?_⟩
  intro first second third fourth
  obtain ⟨b, u, v, s, x, y, z, launch, cursor, init⟩ := before first second third
  obtain ⟨w, path, full⟩ := init.complete entry
  obtain ⟨d, e, outputs, frame, localTx, copied, pass⟩ := full.finish entry info.sizes fourth
  exact ⟨b, u, v, s, x, y, z, w, d, e, launch, cursor, init, path, full,
    outputs, frame, localTx, copied, pass⟩

/-- The input copy result holds under block weight and membership. -/
theorem rvLegacyInputs_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputs tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyInputs (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
