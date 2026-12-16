import BtcLean.Impl.ISA.RV64.EngineWitnessSigningTableState
import BtcLean.Impl.ISA.Spend.KeyHashLegacyResetRV64

/-!
  # The selected RV64 signing writer interface

  Checked claims:
  * The actual initialized digest reaches the checked assertion call.
  * Each independent scratch choice resumes with the measured method.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer

variable {method : UInt8} {verdict : Bool}

/-- The actual Reset and its caller select the next runtime invocation. -/
def RVTableThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → Prop) : Prop :=
  RVResetThrough tx i input hash signature key method verdict fun ptr w g x z =>
    ∃ d, WriterRequest permissions z d ∧ HashState x d ∧
      (∀ scratch, ∃ e, TableGrant scratch d e ∧ TableState x e ∧ next ptr w g x e)

/-- The actual assertion request admits the explicit no-cache-update
response. The returned table identifies the original empty digest. -/
def RVLegacyTable (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVTableThrough tx i input hash signature key method verdict fun _ _ _ _ e =>
    e.pc = btcdRV64DoubleHashRawBase + 158 ∧ WriterWords e.mem (e.regs 10) ∧
      HashInitial e.mem (readLE e.mem (driverSP + 96) 8)

/-- Every scratch choice on this ordinary path preserves the real Reset
result and produces the typed writer table at the caller continuation. -/
theorem rvLegacyTable (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTable tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyReset bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyReset RVResetThrough at path
  unfold RVLegacyTable RVTableThrough RVResetThrough
  apply RVHashStateThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨z, result, state, ptr, _⟩
  obtain ⟨d, req⟩ := result.assertion state
  have retained := state.requested req
  refine ⟨z, result, state, ptr, d, req, retained, ?_⟩
  intro scratch
  obtain ⟨e, grant⟩ := retained.tableGrant req scratch
  have ready := grant.state retained req (req.mem.symm ▸ result.initial) (req.mem.symm ▸ ptr)
  exact ⟨e, grant, ready, grant.pc, grant.ptr.symm ▸ ready.words, ready.ptr.symm ▸ ready.initial⟩

/-- The same caller and each explicit reply apply to a transaction
in a block whose weight is within the limit. -/
theorem rvLegacyTable_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyTable tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyTable (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
