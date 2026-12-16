import BtcLean.Impl.ISA.RV64.EngineWitnessSigningPoolMethods
import BtcLean.Impl.ISA.Spend.KeyHashLegacyEncoderRV64

/-!
  # The serializer pool in the selected RV64 caller

  Checked claims:
  * The initialized handle and receive target reach the same encoder entry.
  * The channel handle is an explicit post-initialization field.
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

/-- Continue from the encoder with all earlier choices and the initialized
channel and helper images from the same input layout. -/
def RVPoolThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → Prop) : Prop :=
  RVEncoderThrough tx i input hash signature key method verdict fun ptr w b x g =>
    PoolImages g.mem ∧ next ptr w b x g

/-- The initialized channel is readable and nonzero at the selected
encoder. The receive method and its trampoline remain mapped. -/
def RVLegacyPool (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVPoolThrough tx i input hash signature key method verdict fun _ _ _ _ g =>
    readLE g.mem btcdRV64BinarySerializer 8 = SerializerChannel.channel ∧
    readLE g.mem btcdRV64BinarySerializer 8 ≠ 0 ∧
    Text.Mapped btcdRV64SelectRecvBase btcdRV64SelectRecv g.mem ∧
    Text.Mapped btcdRV64SelectRecvTrampolineBase btcdRV64SelectRecvTrampoline g.mem ∧
    EncoderMessage tx i hash signature.data method g

/-- The initialized handle and linked receive code survive all preceding
transaction work and runtime scratch choices on the selected caller. -/
theorem rvLegacyPool (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyPool tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyEncoder bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyEncoder RVEncoderThrough RVCallbackThrough at path
  unfold RVLegacyPool RVPoolThrough RVEncoderThrough RVCallbackThrough
  apply RVTableThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry copied ready writer _ _
    ⟨f, start, g, call, _⟩
  have images := call.images writer site cut exit entry copied ready unlock size
  exact ⟨f, start, g, call, images, images.channel, images.initialized,
    images.selectRecv.1, images.selectRecvTrampoline.1, call.message⟩

/-- The same installed serializer fields follow under a block weight bound. -/
theorem rvLegacyPool_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyPool tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyPool (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
