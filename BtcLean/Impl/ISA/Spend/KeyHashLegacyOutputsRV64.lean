import BtcLean.Impl.ISA.RV64.EngineWitnessCloneOutputProgress
import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputsRV64

/-!
  # The regular signing caller reaches the end of both transaction loops

  Checked claims:
  * Each published pointer names the correct copied input or output record.
  * The checked exit at +628 retains both tables, the complete local header
    and the original transaction, including when the output table is empty.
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

open BtcLean.Impl.ISA.Tokenizer (word)

/-- An extension of the signing proof can use the actual fourth grant and
the same full input prefix that produced it. -/
theorem RVInputThrough.advance {P Q : Word → State → State → Prop}
    (path : RVInputThrough tx i input hash signature key method verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : hash.length = 20)
    (more : ∀ {ptr t c w d e fourth} (entry : CloneAt tx.body i method ptr
      (keyHashCode hash signature.data) t c),
      CloneInput tx.body i c.mem tx.body.inputs.val.length w 0 →
      CloneOutputs tx.body entry.space fourth w d e →
      P ptr c e → Q ptr c e) :
    RVInputThrough tx i input hash signature key method verdict Q := by
  unfold RVInputThrough
  apply RVCloneThrough.advance path unlock size
  rintro ptr t c a entry _ _ ⟨info, space, before⟩
  refine ⟨info, space, ?_⟩
  intro first second third fourth
  obtain ⟨b, u, v, s, x, y, z, w, d, e, launch, cursor, init, steps, full,
    outputs, frame, localTx, copied, pass⟩ := before first second third fourth
  exact ⟨b, u, v, s, x, y, z, w, d, e, launch, cursor, init, steps, full,
    outputs, frame, localTx, copied, more entry full outputs pass⟩

/-- Each fourth reply leads to the full output array and the actual taken exit. -/
def RVOutputThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → Prop) : Prop :=
  RVInputThrough tx i input hash signature key method verdict fun ptr c e =>
    ∃ space : TxCopy.Buffers permissions tx.body, ∃ q j y, RV64.CheckedTrace permissions e q ∧
      CloneOutput tx.body i c.mem 0 q ∧ RV64.CheckedTrace space.outputs.grant q j ∧
      CloneOutput tx.body i c.mem tx.body.outputs.val.length j ∧
      RV64.CheckedTrace permissions j y ∧ y.pc = btcdRV64ShallowCopyTxBase + 628 ∧
      y.regs = j.regs ∧ y.mem = j.mem ∧ next ptr c y

/-- The copied rows give the initial signing inputs and every original output field. -/
def RVLegacyOutputs (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVOutputThrough tx i input hash signature key method verdict fun ptr _ y =>
    TxCopy.InputPass y.mem tx.body i ptr (keyHashCode hash signature.data).length 0 0 ∧
    ∀ j (lt : j < tx.body.outputs.val.length),
      readLE y.mem (TxCopy.outputTable + word (8 * j)) 8 = TxCopy.outputRows + word (32 * j) ∧
      TxRecord.OutputAt y.mem (TxCopy.outputRows + word (32 * j))
        (TxFixture.outputScript tx.body j) tx.body.outputs.val[j]

/-- The ordinary caller copies all outputs after the inputs with the measured
length, reaches the terminal branch and retains each original record in order. -/
theorem rvLegacyOutputs (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputs tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold RVLegacyOutputs RVOutputThrough
  apply RVInputThrough.advance (rvLegacyInputs bounds ordered selected spent unlock locking
    size same passed last regular) unlock size
  intro ptr t c w d e fourth entry prior outputs _
  obtain ⟨q, setup, start⟩ := outputs.start entry prior
  obtain ⟨j, run, full⟩ := start.complete entry
  obtain ⟨y, step, test, regs, mem⟩ := full.exit entry
  refine ⟨entry.space, q, j, y, setup, start, run, full, step, test, regs, mem, ?_⟩
  dsimp only
  rw [mem]
  exact ⟨full.inputs.beginInputs entry.tx _ _, fun _ lt => full.done.output entry.tx lt lt⟩

/-- The output copy result holds under block weight and membership. -/
theorem rvLegacyOutputs_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputs tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyOutputs (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
