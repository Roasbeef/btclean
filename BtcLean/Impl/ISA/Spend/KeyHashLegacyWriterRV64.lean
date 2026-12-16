import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWriter
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBufferRV64

/-!
  # The ordinary RV64 signing callback at the hash driver

  Checked claims:
  * The actual driver call uses the mapped callback and leaves the
    +502 return link in x1 on the original stack.
  * The two fields beside that callback recover the body and method
    for the independent preimage. No hash response is assumed.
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

/-- The same ordinary allocation reaches the checked hash driver
with all earlier stack and transaction choices fixed. -/
def RVWriterThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → Prop) : Prop :=
  RVBufferThrough tx i input hash signature key method verdict fun ptr w b =>
    ∃ x, SigningWriter tx i hash signature.data method w b x ∧ next ptr w b x

/-- Both the entry PC and the callback address from x10 name installed
code. The actual captures recover the ordinary signing preimage. -/
def RVLegacyWriter (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVWriterThrough tx i input hash signature key method verdict fun _ _ _ x =>
    Text.Mapped x.pc btcdRV64DoubleHashRaw x.mem ∧
    Text.Mapped (readLE x.mem (x.regs 10) 8) btcdRV64CalcSignatureHashFunc x.mem ∧
    SigningMessage tx i hash signature.data method x.mem (x.regs 10)

/-- The reached hash driver has the correct transaction and method
at the actual callback. The driver has yet to execute. -/
theorem rvLegacyWriter (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyWriter tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyBuffer bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyBuffer RVBufferThrough at path
  unfold RVLegacyWriter RVWriterThrough RVBufferThrough
  apply RVInputSliceThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry copied ready ⟨before, a, ask, replies⟩
  refine ⟨before, a, ask, ?_⟩
  intro scratch
  obtain ⟨b, grant, held, after, _⟩ := replies scratch
  obtain ⟨x, writer⟩ := grant.writer site cut exit entry copied ready selected rfl unlock
    size regular ask
  refine ⟨b, grant, held, after, x, writer, ?_, (writer.capture.callback writer.linked).1,
    writer.message⟩
  rw [writer.call.pc]
  exact (SigningSerial.driver writer.linked).1

/-- Block membership and the weight bound suffice for the same measured driver call. -/
theorem rvLegacyWriter_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyWriter tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyWriter (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
