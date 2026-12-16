import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputSent
import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputsWrittenRV64

/-!
  # The RV64 serialization through the output count

  Checked claims:
  * All inputs reach the output count call under the original choices.
  * The updated stream includes the complete, independently counted output length.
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

open BtcLean.Serialize BtcLean.Impl.ISA.RV64

/-- The completed input cursor and its stream remain available to the
next proof under every earlier choice of private storage. -/
theorem RVInputsWrittenThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVInputsWrittenThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d u : State},
      InputsComplete x.mem tx i hash signature.data method ptr u →
      P ptr w b x d u → Q ptr w b x d u) :
    RVInputsWrittenThrough tx i input hash signature key method verdict Q := by
  unfold RVInputsWrittenThrough at path ⊢
  apply RVCountWrittenThrough.advance path
  intro ptr w b x d t v scratch update ctx ready next
  obtain ⟨s, run, cursor, rest⟩ := next
  refine ⟨s, run, cursor, fun choices => ?_⟩
  obtain ⟨u, steps, done, after⟩ := rest choices
  exact ⟨u, steps, done, more done after⟩

/-- The output count is sent after every input, with a separate private
stack for its own SHA call. This includes zero outputs. -/
def RVOutputCountThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVInputsWrittenThrough tx i input hash signature key method verdict fun ptr w b x d u =>
    ∀ scratch, ∃ v, OutputCountSent x.mem tx i hash signature.data method ptr scratch u v ∧
      next ptr w b x d v

/-- On return to the body encoder at +384 the running SHA state contains
the version, the counted input vector and the output count. -/
def RVLegacyOutputCount (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVOutputCountThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdRV64TxEncodeBodyBase + 384 ∧ v.regs 2 = bodySP ∧
    v.regs 10 = 0 ∧ v.regs 11 = 0 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ShaStream.At v.mem hashPtr (SerializerOutputs.bytes body 0)

/-- The measured header and completed input loop determine the precise
CompactSize width, bytes, receiver, and actual output-count return. -/
theorem rvLegacyOutputCount (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputCount tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyInputsWritten bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyInputsWritten at path
  unfold RVLegacyOutputCount RVOutputCountThrough
  apply RVInputsWrittenThrough.advance path
  intro ptr w b x d u done _ scratch
  obtain ⟨v, sent⟩ := done.transmit scratch
  obtain ⟨pc, stack, _, ok⟩ := sent.returned
  exact ⟨v, sent, pc, stack, ok.1, ok.2, size, sent.ready.stream⟩

/-- The block weight bound suffices for the same output-count return. -/
theorem rvLegacyOutputCount_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputCount tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyOutputCount (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
