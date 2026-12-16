import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCallback
import BtcLean.Impl.ISA.Spend.KeyHashLegacyTableRV64

/-!
  # The RV64 signing callback on the selected transaction

  Checked claims:
  * Each choice of assertion scratch leads to the actual indirect call.
  * The callee receives the writer and the independent signing message.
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

/-- Continue from the writer lookup while retaining the same closure,
transaction, selected script and all choices of private stack. -/
theorem RVTableThrough.advance {P Q : Word → State → State → State → State → Prop}
    (path : RVTableThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t c y z w g x d e : State} {scratch : Memory},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 116 →
      StripReturned (u.regs 10) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 10) (keyHashCode hash signature.data) t c →
      CloneCopied tx.body i method (u.regs 10) (keyHashCode hash signature.data) c y z →
      SigningReady tx.body i method (u.regs 10) (keyHashCode hash signature.data).length z w →
      SigningWriter tx i hash signature.data method w g x →
      TableGrant scratch d e → TableState x e →
      P (u.regs 10) w g x e → Q (u.regs 10) w g x e) :
    RVTableThrough tx i input hash signature key method verdict Q := by
  unfold RVTableThrough RVResetThrough at path ⊢
  apply RVHashStateThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry copied ready writer _ _ _
    ⟨z, result, state, ptr, d, req, retained, replies⟩
  refine ⟨z, result, state, ptr, d, req, retained, ?_⟩
  intro scratch
  obtain ⟨e, fresh, after, out⟩ := replies scratch
  exact ⟨e, fresh, after, more site cut exit entry copied ready writer fresh after out⟩

/-- Extend the same concrete writer invocation to the serializer callback. -/
def RVCallbackThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → Prop) : Prop :=
  RVTableThrough tx i input hash signature key method verdict fun ptr w g x e =>
    ∃ f, CallbackAt tx i hash signature.data method ptr e f ∧ next ptr w g x f

/-- The real callback arguments identify the initial receiver and writer.
The two captured fields determine the legacy signing message. -/
def RVLegacyCallback (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVCallbackThrough tx i input hash signature key method verdict fun _ _ _ _ f =>
    f.pc = btcdRV64CalcSignatureHashFuncBase ∧ f.regs 1 = btcdRV64DoubleHashRawBase + 176 ∧
      WriterWords f.mem (f.regs 10) ∧ HashInitial f.mem (f.regs 11) ∧
      SigningMessage tx i hash signature.data method f.mem (f.regs 26)

/-- The ordinary path enters the serialization callback with the edited
transaction and method under every prior runtime scratch choice. -/
theorem rvLegacyCallback (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyCallback tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyTable bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyTable at path
  unfold RVLegacyCallback RVCallbackThrough
  apply RVTableThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry copied ready writer fresh state _
  obtain ⟨f, atCall⟩ := state.callback fresh writer site cut exit entry copied ready selected rfl
    unlock size regular
  exact ⟨f, atCall, atCall.call.pc, atCall.call.link, atCall.table, atCall.initial, atCall.message⟩

/-- The weight bound of the enclosing block suffices for the same callback. -/
theorem rvLegacyCallback_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyCallback tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyCallback (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
