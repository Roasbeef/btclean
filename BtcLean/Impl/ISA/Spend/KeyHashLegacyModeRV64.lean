import BtcLean.Impl.ISA.RV64.EngineWitnessSigningState
import BtcLean.Impl.ISA.Spend.KeyHashLegacyScriptsRV64

/-!
  # Output counts for the ordinary RV64 signing method

  Checked claims:
  * The caller reads the measured base type and selects the legacy
    output count before any sequence or blank output edits.
  * The ordinary branch, NONE and in-range SINGLE reach their actual
    successor PCs with the completed input scripts intact.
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

/-- A continuation can use the actual copied transaction and terminal
input script test, with all allocation choices kept in the same order. -/
theorem RVScriptsThrough.advance {P Q : Word → State → State → State → State → Prop}
    (path : RVScriptsThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t c y z b w : State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 116 →
      StripReturned (u.regs 10) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 10) (keyHashCode hash signature.data) t c →
      CloneCopied tx.body i method (u.regs 10) (keyHashCode hash signature.data) c y z →
      SigningCursor tx.body i (u.regs 10) (keyHashCode hash signature.data).length z
        tx.body.inputs.val.length b →
      w.pc = btcdRV64CalcSignatureHashBase + 360 → w.regs = b.regs → w.mem = b.mem →
      P (u.regs 10) c z b w → Q (u.regs 10) c z b w) :
    RVScriptsThrough tx i input hash signature key method verdict Q := by
  unfold RVScriptsThrough
  apply RVOutputThrough.advance path
  rintro _ _ _ _ _ _ _ _ site cut exit entry _ _ _ _ ⟨space, z, a, b, w, copied, start, init, run,
    full, last, pc, regs, mem, before⟩
  exact ⟨space, z, a, b, w, copied, start, init, run, full, last, pc, regs, mem,
    more site cut exit entry copied full pc regs mem before⟩

/-- The selected base type reaches its mode-specific entry with the
independently calculated output count and the retained arrays. -/
def RVModeThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → Prop) : Prop :=
  RVScriptsThrough tx i input hash signature key method verdict fun ptr c z _ w =>
    ∃ u, RV64.CheckedTrace permissions w u ∧ ModePoint tx.body i method u ∧
      SigningState tx.body i method ptr (keyHashCode hash signature.data).length z 0 0 u ∧
      next ptr c z u

/-- The original program and all three possible output counts are
tied to the actual mode read in the reached frame. -/
def RVLegacyMode (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVModeThrough tx i input hash signature key method verdict fun _ _ _ u =>
    TxCopy.OutputSlice u.mem (signingSP + 104) i tx.body.outputs.val.length method.toUInt32

/-- The caller chooses the exact legacy output count and proceeds to
the first blanking, sequence, or input-slice test. -/
theorem rvLegacyMode (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyMode tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold RVLegacyMode RVModeThrough
  apply RVScriptsThrough.advance (rvLegacyScripts bounds ordered selected spent unlock locking
    size same passed last regular)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ entry copied full pc regs mem _
  obtain ⟨u, run, point, state⟩ := full.mode entry copied pc regs mem regular
  exact ⟨u, run, point, state, state.header.outputs⟩

/-- The same mode choice follows under the block weight bound. -/
theorem rvLegacyMode_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyMode tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyMode (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
