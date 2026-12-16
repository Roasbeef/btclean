import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputsWrittenX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputSent

/-!
  # The x86-64 CompactSize output count

  Checked claims:
  * The actual output-vector length follows the entire encoded input vector.
  * The count writer returns with the live serializer and a nil error.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8}

open BtcLean.Serialize

/-- Continue with the measured complete input stream after every
private stack choice made by the transaction serializer. -/
theorem XInputsWrittenThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XInputsWrittenThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q u : X86.State},
      InputsComplete tx i hash signature.data method ptr q u →
      P ptr w g x q u → Q ptr w g x q u) :
    XInputsWrittenThrough tx i input hash signature key method verdict Q := by
  unfold XInputsWrittenThrough at path ⊢
  apply XCountWrittenThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨s, start, cur, children⟩
  refine ⟨s, start, cur, ?_⟩
  intro choices
  obtain ⟨u, run, done, rest⟩ := children choices
  exact ⟨u, run, done, more done rest⟩

/-- Append the actual output count under an independent SHA stack. -/
def XOutputCountThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XInputsWrittenThrough tx i input hash signature key method verdict fun ptr w g x q u =>
    ∀ scratch, ∃ v, OutputCountSent tx i hash signature.data method ptr q scratch u v ∧
      next ptr w g x q v

/-- At the actual count return the writer has the version, counted
inputs and the measured CompactSize length of the edited outputs. -/
def XLegacyOutputCount (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XOutputCountThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdAMD64TxEncodeBodyBase + 539 ∧ v.regs 0 = 0 ∧ v.regs 3 = 0 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ShaStream.At v.mem hashPtr (SerializerOutputs.bytes body 0)

/-- All ordinary signing paths transmit the count of effective
outputs, including the empty vector and truncated SINGLE vector. -/
theorem xLegacyOutputCount (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputCount tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyInputsWritten bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyInputsWritten at path
  unfold XLegacyOutputCount XOutputCountThrough
  apply XInputsWrittenThrough.advance path
  intro ptr w g x q u done _ scratch
  obtain ⟨v, sent⟩ := done.transmit regular scratch
  obtain ⟨pc, _, _, _, _, _, _, ok, err⟩ := sent.returned
  exact ⟨v, sent, pc, ok, err, size, sent.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyOutputCount_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputCount tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyOutputCount (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
