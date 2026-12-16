import BtcLean.Impl.ISA.RV64.EngineWitnessSigningSequenceExit
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBlankedRV64

/-!
  # Both RV64 signing sequence loops

  Checked claims:
  * NONE and SINGLE write zero only to sequences other than the selected one.
  * Both the completed inputs and all previous output edits survive to the
    ANYONECANPAY decision on the same selected transaction.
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

/-- The blank prefix and sequence choice belong to the copied caller
that supplied the earlier checked transaction. -/
theorem RVBlankedThrough.advance {P Q : Word → State → State → State → Prop}
    (path : RVBlankedThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t c y z w : State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 116 →
      StripReturned (u.regs 10) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 10) (keyHashCode hash signature.data) t c →
      CloneCopied tx.body i method (u.regs 10) (keyHashCode hash signature.data) c y z →
      SigningState tx.body i method (u.regs 10) (keyHashCode hash signature.data).length z
        0 (TxCopy.blankCount i method.toUInt32) w →
      SigningSequenceChoice tx.body method w →
      P (u.regs 10) c z w → Q (u.regs 10) c z w) :
    RVBlankedThrough tx i input hash signature key method verdict Q := by
  unfold RVBlankedThrough
  apply RVModeThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry copied _ _
    ⟨space, x, v, run, step, work, point, before⟩
  exact ⟨space, x, v, run, step, work, point, more site cut exit entry copied work point before⟩

/-- The pass uses only the existing grants for table and array access.
The terminal count check runs with the original permissions. -/
def RVSequencesThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → Prop) : Prop :=
  RVBlankedThrough tx i input hash signature key method verdict fun ptr c z w =>
    ∃ (space : TxCopy.Buffers permissions tx.body) (x v : State),
      RV64.CheckedTrace space.outputs.grant w x ∧ RV64.CheckedTrace permissions x v ∧
      SigningState tx.body i method ptr (keyHashCode hash signature.data).length z
        (TxCopy.sequenceCount method.toUInt32 tx.body.inputs.val.length)
        (TxCopy.blankCount i method.toUInt32) v ∧
      v.pc = btcdRV64CalcSignatureHashBase + 414 ∧ next ptr c z v

/-- All modes reach the same input-slice test with the actual
selected index and the independently specified sequence edits. -/
def RVLegacySequences (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVSequencesThrough tx i input hash signature key method verdict fun ptr _ _ v =>
    TxCopy.InputPass v.mem tx.body i ptr (keyHashCode hash signature.data).length
      tx.body.inputs.val.length (TxCopy.sequenceCount method.toUInt32 tx.body.inputs.val.length)

/-- The ordinary signing path completes the required sequence edits
and preserves the copied output fields through both active loops. -/
theorem rvLegacySequences (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacySequences tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold RVLegacySequences RVSequencesThrough
  apply RVBlankedThrough.advance (rvLegacyBlanked bounds ordered selected spent unlock locking
    size same passed last regular)
  intro _ _ _ _ _ _ _ _ _ _ _ _ entry copied work choice _
  obtain ⟨x, v, run, step, done, pos⟩ := work.sequences entry copied choice
  exact ⟨entry.space, x, v, run, step, done, pos, done.data.1⟩

/-- Block membership and the weight bound also suffice for these sequence edits. -/
theorem rvLegacySequences_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacySequences tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacySequences (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
