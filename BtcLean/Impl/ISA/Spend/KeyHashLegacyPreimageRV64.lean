import BtcLean.Impl.ISA.RV64.EngineWitnessSigningPreimage
import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputSliceRV64

/-!
  # The measured ordinary RV64 signing preimage

  Checked claims:
  * Reading the working body and full method at the converged caller
    recovers the legacy preimage and digest through the Lean codec.
  * The statement is about measured memory before running the machine
    serializer or the hash driver.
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

/-- The completed signing view is available with the exact earlier
script and copy that reached it for every allocator choice. -/
theorem RVInputSliceThrough.advance {P Q : Word → State → State → State → Prop}
    (path : RVInputSliceThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t c y z w : State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 116 →
      StripReturned (u.regs 10) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 10) (keyHashCode hash signature.data) t c →
      CloneCopied tx.body i method (u.regs 10) (keyHashCode hash signature.data) c y z →
      SigningReady tx.body i method (u.regs 10) (keyHashCode hash signature.data).length z w →
      P (u.regs 10) c z w → Q (u.regs 10) c z w) :
    RVInputSliceThrough tx i input hash signature key method verdict Q := by
  unfold RVInputSliceThrough
  apply RVSequencesThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry copied _ _ ⟨w, run, ready, before⟩
  exact ⟨w, run, ready, more site cut exit entry copied ready before⟩

/-- The converged caller's working transaction and method have the
independent legacy preimage and digest at the selected input index. -/
def RVLegacyPreimage (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVInputSliceThrough tx i input hash signature key method verdict fun _ _ _ w =>
    SigningPreimage tx i hash signature.data method w.mem

/-- On the ordinary path the completed transaction encodes the exact
legacy signing preimage, including the original four-byte method. -/
theorem rvLegacyPreimage (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyPreimage tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold RVLegacyPreimage
  apply RVInputSliceThrough.advance (rvLegacyInputSlice bounds ordered selected spent unlock
    locking size same passed last regular)
  intro _ _ _ _ _ _ _ _ _ site cut exit entry copied ready _
  exact ready.preimage site cut exit entry copied selected rfl unlock size regular

/-- Block membership and the weight bound suffice for the same measured preimage. -/
theorem rvLegacyPreimage_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyPreimage tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyPreimage (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
