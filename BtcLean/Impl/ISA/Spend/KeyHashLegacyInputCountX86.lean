import BtcLean.Impl.ISA.X86.EngineWitnessSigningCountAt
import BtcLean.Impl.ISA.Spend.KeyHashLegacyVersionWrittenX86

/-!
  # The live input count after the first write

  Checked claims:
  * The body reaches the CompactSize entry with the length of
    the independent modified transaction's input vector.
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

/-- The checked base-mode branch extends each prior writer response. -/
def XInputCountThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XWrittenThrough tx i input hash signature key method verdict fun ptr w g x q t =>
    ∃ d, InputCountAt tx.body method q t d ∧ next ptr w g x q d

/-- The measured DI argument is the count in the modified vector,
with only the original version in the stream at this point. -/
def XLegacyInputCount (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XInputCountThrough tx i input hash signature key method verdict fun _ _ _ _ _ d =>
    d.pc = btcdAMD64WriteVarIntBufBase ∧ Text.Mapped d.pc btcdAMD64WriteVarIntBuf d.mem ∧
    readLE d.mem (d.regs 4) 8 = btcdAMD64TxEncodeBodyBase + 325 ∧
    ShaStream.At d.mem (d.regs 3) (Codec.encode tx.body.version) ∧
    ∀ size : hash.length = 20, d.regs 7 = word (LegacySigning.modified tx.body i
      (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32).inputs.val.length

/-- The body skips the optional witness marker, reloads the measured
length and reaches WriteVarIntBuf with the real writer pair. -/
theorem xLegacyInputCount (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputCount tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyVersionWritten bounds ordered selected spent unlock locking size same passed
    last regular
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  unfold XLegacyVersionWritten XWrittenThrough XVersionThrough at path
  unfold XLegacyInputCount XInputCountThrough XWrittenThrough XVersionThrough
  apply XBodyThrough.advance path
  rintro _ _ _ _ _ _ entry _ ⟨a, state, req, replies⟩
  refine ⟨a, state, req, ?_⟩
  intro scratch
  obtain ⟨t, reply, written, _⟩ := replies scratch
  obtain ⟨d, current⟩ := written.countAt entry valid bounds
  have mapped := (SigningSerial.countEncoder current.linked).1
  rw [← current.call.pc] at mapped
  refine ⟨t, reply, written, d, current, current.call.pc, mapped, current.link, ?_, ?_⟩
  · rw [current.call.writer.2]
    exact current.stream
  intro h
  rw [current.call.count, inputCount_eq valid (LegacyInputs.keyHashScript hash signature.data h)]

/-- This result also follows under block weight and membership. -/
theorem xLegacyInputCount_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputCount tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyInputCount (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
