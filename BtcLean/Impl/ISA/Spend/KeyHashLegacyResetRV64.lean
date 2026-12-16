import BtcLean.Impl.ISA.RV64.EngineWitnessSigningResetReady
import BtcLean.Impl.ISA.Spend.KeyHashLegacyHashStateRV64

/-!
  # The initialized digest in the RV64 ordinary signing driver

  Checked claims:
  * Each permitted scratch choice reaches the same linked Reset
    and checked RET after the eight word and two counter stores.
  * The receiver reloaded at +100 has the independent initial state.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer

variable {method : UInt8} {verdict : Bool}

/-- Extend the caller after allocation without changing the selected
inputs, transaction copies or any prior runtime choice. -/
theorem RVHashStateThrough.advance {P Q : Word → State → State → State → State → Prop}
    (path : RVHashStateThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t c y z w g x k a : State} {scratch : Memory},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 116 →
      StripReturned (u.regs 10) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 10) (keyHashCode hash signature.data) t c →
      CloneCopied tx.body i method (u.regs 10) (keyHashCode hash signature.data) c y z →
      SigningReady tx.body i method (u.regs 10) (keyHashCode hash signature.data).length z w →
      SigningWriter tx i hash signature.data method w g x →
      HashRequest x k → HashGrant scratch k a → HashState x a →
      P (u.regs 10) w g x a → Q (u.regs 10) w g x a) :
    RVHashStateThrough tx i input hash signature key method verdict Q := by
  unfold RVHashStateThrough RVWriterThrough RVBufferThrough at path ⊢
  apply RVInputSliceThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry copied ready ⟨before, b, ask, replies⟩
  refine ⟨before, b, ask, ?_⟩
  intro first
  obtain ⟨g, grant, held, after, x, writer, k, req, results⟩ := replies first
  refine ⟨g, grant, held, after, x, writer, k, req, ?_⟩
  intro scratch
  obtain ⟨a, fresh, state, result⟩ := results scratch
  exact ⟨a, fresh, state, more site cut exit entry copied ready writer req fresh state result⟩

/-- Continue with the actual method return, saved pointer and driver frame. -/
def RVResetThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → Prop) : Prop :=
  RVHashStateThrough tx i input hash signature key method verdict fun ptr w g x y =>
    ∃ z, ResetReturn y z ∧ HashState x z ∧ readLE z.mem (driverSP + 96) 8 = hashPtr ∧
      next ptr w g x z

/-- Reloading the saved receiver from the driver at +100 gives the
SHA-256 initial values, empty block and zero counters. -/
def RVLegacyReset (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVResetThrough tx i input hash signature key method verdict fun _ _ _ _ z =>
    z.pc = btcdRV64DoubleHashRawBase + 100 ∧ HashInitial z.mem (readLE z.mem (driverSP + 96) 8)

/-- The same selected ordinary signing caller reaches the first
instruction after the linked Reset with a fully initialized digest. -/
theorem rvLegacyReset (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyReset tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyHashState bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyHashState at path
  unfold RVLegacyReset RVResetThrough
  apply RVHashStateThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fresh state ⟨pc, _⟩
  obtain ⟨z, result⟩ := fresh.resetReturn state pc
  have ptr := (result.slots state).2.2
  exact ⟨z, result, result.ready state, ptr, result.pc, ptr.symm ▸ result.initial⟩

/-- Block membership and the weight bound suffice for the same linked Reset. -/
theorem rvLegacyReset_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyReset tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyReset (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
