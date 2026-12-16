import BtcLean.Impl.ISA.X86.EngineWitnessSigningWriter
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBufferX86

/-!
  # The linked legacy hash driver

  Checked claims:
  * Every ordinary response reaches the linked driver with the
    actual callback, transaction and method captured together. Their
    independent serialization gives the original signing preimage.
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

/-- The reached ordinary allocation response continues into the
hash driver with its own closure and all earlier data preserved. -/
def XWriterThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → Prop) : Prop :=
  XBufferThrough tx i input hash signature key method verdict fun ptr w g =>
    ∃ x, SigningWriter tx i hash signature.data method w g x ∧ next ptr w g x

/-- The instruction pointer and the callback entry read from AX
both name their installed code. The actual argument supplies the
independently serialized transaction and hash method. -/
def XLegacyWriter (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XWriterThrough tx i input hash signature key method verdict fun _ _ _ x =>
    Text.Mapped x.pc btcdAMD64DoubleHashRaw x.mem ∧
    Text.Mapped (readLE x.mem (x.regs 0) 8) btcdAMD64CalcSignatureHashFunc x.mem ∧
    SigningMessage tx i hash signature.data method x.mem (x.regs 0)

/-- The ordinary path enters the actual driver with the selected
transaction and method read through the live callback. This
claim stops before the driver executes. -/
theorem xLegacyWriter (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyWriter tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyBuffer bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyBuffer XBufferThrough at path
  unfold XLegacyWriter XWriterThrough XBufferThrough
  apply XInputSliceThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry start copy _ ready
    ⟨before, k, req, replies⟩
  refine ⟨before, k, req, ?_⟩
  intro scratch
  obtain ⟨g, grant, held, after, _⟩ := replies scratch
  obtain ⟨x, writer⟩ := grant.writer site cut exit entry start copy ready selected
    unlock size regular req
  refine ⟨g, grant, held, after, x, writer, ?_, ?_, writer.message⟩
  · rw [writer.call.pc]
    exact (SigningSerial.driver writer.linked).1
  rw [writer.capture.1]
  exact (SigningSerial.callback writer.linked).1

/-- This result also follows under block weight and membership. -/
theorem xLegacyWriter_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyWriter tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyWriter (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
