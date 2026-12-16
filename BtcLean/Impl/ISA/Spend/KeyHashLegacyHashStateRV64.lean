import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHashState
import BtcLean.Impl.ISA.Spend.KeyHashLegacyWriterRV64

/-!
  # Allocating the ordinary RV64 signing digest

  Checked claims:
  * The hash driver clears the caller result and uses the actual
    descriptor in a checked call to the allocation service.
  * Each modeled private stack choice gives a zeroed 120-byte digest,
    retains both outer links and resumes at +94 before Reset.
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

/-- Each typed allocation request starts from the same driver entry.
The allocator supplies fresh storage and independently chosen scratch. -/
def RVHashStateThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → Prop) : Prop :=
  RVWriterThrough tx i input hash signature key method verdict fun ptr w b x =>
    ∃ k, HashRequest x k ∧ ∀ privateStack, ∃ y, HashGrant privateStack k y ∧
      HashState x y ∧ next ptr w b x y

/-- At +94 the returned digest is zeroed and the Reset method named
by the interface table is present in the very same memory. -/
def RVLegacyHashState (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVHashStateThrough tx i input hash signature key method verdict fun _ _ _ _ y =>
    y.pc = btcdRV64DoubleHashRawBase + 94 ∧
    (∀ j, j < 120 → y.mem (y.regs 10 + word j) = 0) ∧
    Text.Mapped (readLE y.mem (btcdRV64HashITabBase + 32) 8) btcdRV64ShaReset y.mem

/-- The measured driver allocates its own fresh state and retains the
outer closure and link for every permitted private stack. -/
theorem rvLegacyHashState (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyHashState tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyWriter bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyWriter RVWriterThrough RVBufferThrough at path
  unfold RVLegacyHashState RVHashStateThrough RVWriterThrough RVBufferThrough
  apply RVInputSliceThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry copied ready ⟨before, a, ask, replies⟩
  refine ⟨before, a, ask, ?_⟩
  intro scratch
  obtain ⟨b, grant, held, after, x, writer, _⟩ := replies scratch
  obtain ⟨k, req⟩ := writer.ask site cut exit entry copied ready unlock size
  refine ⟨b, grant, held, after, x, writer, k, req, ?_⟩
  intro privateStack
  obtain ⟨y, fresh⟩ := req.grant privateStack
  have state := fresh.state writer req
  refine ⟨y, fresh, state, fresh.caller.1.trans req.call.2.1, ?_, ?_⟩
  · rw [fresh.ptr]
    exact fresh.clear
  · rw [state.methods.writer.reset]
    exact state.methods.shaReset.1

/-- Block membership and the weight bound suffice for the same driver allocation. -/
theorem rvLegacyHashState_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyHashState tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyHashState (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
