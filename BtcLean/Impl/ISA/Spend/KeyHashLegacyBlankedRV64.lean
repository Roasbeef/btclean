import BtcLean.Impl.ISA.RV64.EngineWitnessSigningBlankExit
import BtcLean.Impl.ISA.Spend.KeyHashLegacyModeRV64

/-!
  # The RV64 signing transaction after the blank output loop

  Checked claims:
  * In-range SINGLE blanks exactly the copied rows before the selected output.
  * NONE and the remaining methods retain every copied output record.
  * The same reached state carries complete input scripts and the next loop position.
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

/-- The active mode and copied transaction are available on the same
reached frame for the next mode-specific edits. -/
theorem RVModeThrough.advance {P Q : Word → State → State → State → Prop}
    (path : RVModeThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t c y z w : State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 116 →
      StripReturned (u.regs 10) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 10) (keyHashCode hash signature.data) t c →
      CloneCopied tx.body i method (u.regs 10) (keyHashCode hash signature.data) c y z →
      SigningState tx.body i method (u.regs 10) (keyHashCode hash signature.data).length z 0 0 w →
      ModePoint tx.body i method w →
      P (u.regs 10) c z w → Q (u.regs 10) c z w) :
    RVModeThrough tx i input hash signature key method verdict Q := by
  unfold RVModeThrough
  apply RVScriptsThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ site cut exit entry copied _ _ _ _ ⟨u, run, point, work, before⟩
  exact ⟨u, run, point, work, more site cut exit entry copied work point before⟩

/-- The trace includes all output stores under the four measured grants
and the read-only exit under the original permissions. -/
def RVBlankedThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → Prop) : Prop :=
  RVModeThrough tx i input hash signature key method verdict fun ptr c z w =>
    ∃ (space : TxCopy.Buffers permissions tx.body) (x v : State),
      RV64.CheckedTrace space.outputs.grant w x ∧ RV64.CheckedTrace permissions x v ∧
      SigningState tx.body i method ptr (keyHashCode hash signature.data).length z 0
        (TxCopy.blankCount i method.toUInt32) v ∧ SigningSequenceChoice tx.body method v ∧
      next ptr c z v

/-- Every copied output is either the exact blank or an unchanged
original, according to its position and the actual method. -/
def RVLegacyBlanked (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVBlankedThrough tx i input hash signature key method verdict fun _ _ _ v =>
    TxCopy.OutputPass v.mem tx.body (TxCopy.blankCount i method.toUInt32)

/-- The ordinary signing caller completes every required output edit
and chooses the next sequence loop on that same transaction. -/
theorem rvLegacyBlanked (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyBlanked tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold RVLegacyBlanked RVBlankedThrough
  apply RVModeThrough.advance (rvLegacyMode bounds ordered selected spent unlock locking
    size same passed last regular)
  intro _ _ _ _ _ _ _ _ _ _ _ _ entry copied work choice _
  obtain ⟨x, v, run, step, done, pos⟩ := work.blanked entry copied regular choice
  exact ⟨entry.space, x, v, run, step, done, pos, done.data.2⟩

/-- The same blank prefix is established under the block weight bound. -/
theorem rvLegacyBlanked_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyBlanked tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyBlanked (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
