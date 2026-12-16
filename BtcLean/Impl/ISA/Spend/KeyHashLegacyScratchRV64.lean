import BtcLean.Impl.ISA.RV64.EngineWitnessSigningScratchState
import BtcLean.Impl.ISA.Spend.KeyHashLegacyReceiveRV64

/-!
  # A fresh serialization buffer for the selected RV64 caller

  Checked claims:
  * The empty response reaches the linked byte allocator.
  * The second private stack choice follows the measured request.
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

/-- The receive and allocation use independent stack snapshots in call
order. Each earlier choice determines one allocation request. -/
def RVScratchThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → Prop) : Prop :=
  RVReceiveThrough tx i input hash signature key method verdict fun ptr w b x k =>
    ∀ first, ∃ e a, Received first k e ∧ ScratchCall e a ∧
      ∀ second, ∃ r, ScratchGrant second a r ∧ ScratchAt method k r ∧ next ptr w b x r

/-- At the reached continuation, all eight returned bytes are zero
and both links, all five arguments and the signing method survive. -/
def RVLegacyScratch (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVScratchThrough tx i input hash signature key method verdict fun _ _ _ _ r =>
    r.pc = btcdRV64TxEncodeBase + 124 ∧ r.regs 10 = SerializerChannel.buffer ∧
    (∀ j, j < 8 → r.mem (r.regs 10 + word j) = 0) ∧ SerializerSlots method r.mem ∧
    readLE r.mem btcdRV64BinarySerializer 8 = SerializerChannel.channel

/-- The product of the empty-pool and makeslice contracts with the
linked instructions gives an actual fresh slice on this selected path. -/
theorem rvLegacyScratch (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyScratch tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyReceive bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyReceive RVReceiveThrough RVPoolThrough RVEncoderThrough RVCallbackThrough at path
  unfold RVLegacyScratch RVScratchThrough RVReceiveThrough RVPoolThrough RVEncoderThrough
    RVCallbackThrough
  apply RVTableThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨f, start, g, enc, pool, k, ask, _⟩
  refine ⟨f, start, g, enc, pool, k, ask, ?_⟩
  intro first
  obtain ⟨e, a, receive, call, grant⟩ := ask.allocate first
  refine ⟨e, a, receive, call, ?_⟩
  intro second
  obtain ⟨r, fresh, state⟩ := grant second
  exact ⟨r, fresh, state, state.pc, state.ptr, state.clear, state.slots, state.images.channel⟩

/-- Block weight gives the same selected caller and fresh buffer. -/
theorem rvLegacyScratch_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyScratch tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyScratch (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
