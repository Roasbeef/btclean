import BtcLean.Impl.ISA.RV64.EngineWitnessSigningReady
import BtcLean.Impl.ISA.Spend.KeyHashLegacySequencesRV64

/-!
  # The RV64 signing input slice

  Checked claims:
  * The saved method determines the full input table or its selected element.
  * The original selected index is used before any pointer adjustment.
  * The effective input and output headers and all rows reach the same caller.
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

/-- The same transaction and sequence edits are available to the
next input-slice test for every earlier allocator choice. -/
theorem RVSequencesThrough.advance {P Q : Word → State → State → State → Prop}
    (path : RVSequencesThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t c y z w : State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 116 →
      StripReturned (u.regs 10) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 10) (keyHashCode hash signature.data) t c →
      CloneCopied tx.body i method (u.regs 10) (keyHashCode hash signature.data) c y z →
      SigningState tx.body i method (u.regs 10) (keyHashCode hash signature.data).length z
        (TxCopy.sequenceCount method.toUInt32 tx.body.inputs.val.length)
        (TxCopy.blankCount i method.toUInt32) w →
      w.pc = btcdRV64CalcSignatureHashBase + 414 →
      P (u.regs 10) c z w → Q (u.regs 10) c z w) :
    RVSequencesThrough tx i input hash signature key method verdict Q := by
  unfold RVSequencesThrough
  apply RVBlankedThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry copied _ _
    ⟨space, x, v, run, step, work, point, before⟩
  exact ⟨space, x, v, run, step, work, point, more site cut exit entry copied work point before⟩

/-- The checked choice starts with the result of the actual sequence pass. -/
def RVInputSliceThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → Prop) : Prop :=
  RVSequencesThrough tx i input hash signature key method verdict fun ptr c z w =>
    ∃ v, RV64.CheckedTrace permissions w v ∧
      SigningReady tx.body i method ptr (keyHashCode hash signature.data).length z v ∧
      next ptr c z v

/-- The two headers in this state identify exactly the selected signing
inputs and outputs before the digest allocation. -/
def RVLegacyInputSlice (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVInputSliceThrough tx i input hash signature key method verdict fun _ _ _ v =>
    TxCopy.SigningSlice v.mem (signingSP + 72 + 8) i tx.body.inputs.val.length method.toUInt32 ∧
    TxCopy.OutputSlice v.mem (signingSP + 72 + 32) i tx.body.outputs.val.length method.toUInt32

/-- ANYONECANPAY selects just the indexed input. All other methods
retain the full table. The edited outputs survive both paths. -/
theorem rvLegacyInputSlice (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputSlice tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold RVLegacyInputSlice RVInputSliceThrough
  apply RVSequencesThrough.advance (rvLegacySequences bounds ordered selected spent unlock locking
    size same passed last regular)
  intro _ _ _ _ _ _ _ _ _ _ _ _ entry copied work pc _
  obtain ⟨v, run, done⟩ := work.ready entry copied pc
  exact ⟨v, run, done, done.header.inputs, done.header.outputs⟩

/-- Block membership and the weight bound suffice for the same slice choice. -/
theorem rvLegacyInputSlice_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputSlice tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyInputSlice (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
