import BtcLean.Impl.ISA.X86.EngineWitnessSigningPoolMethods
import BtcLean.Impl.ISA.Spend.KeyHashLegacyEncoderX86

/-!
  # The initialized serializer pool at x86-64 encoder entry

  Checked claims:
  * The encoder receives the same measured signing body and writer.
  * The channel handle and receive method are present in that memory.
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

/-- Keep the five loaded helpers and records and the initialized
channel together with the selected encoder state. -/
def XPoolThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XEncoderThrough tx i input hash signature key method verdict fun ptr w g x y =>
    PoolImages y.mem ∧ next ptr w g x y

open BtcLean.Serialize

/-- The actual startup field and helper are readable in the encoder's
memory, where the receiver and saved method recover the signing preimage. -/
def XLegacyPool (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XPoolThrough tx i input hash signature key method verdict fun _ _ _ _ y =>
    readLE y.mem btcdAMD64BinarySerializer 8 = SerializerChannel.channel ∧
    readLE y.mem btcdAMD64BinarySerializer 8 ≠ 0 ∧
    Text.Mapped btcdAMD64SelectRecvBase btcdAMD64SelectRecv y.mem ∧
    X86.UserSpan (hashAccess permissions).executable btcdAMD64SelectRecvBase
      btcdAMD64SelectRecv.size ∧
    HashInitial y.mem (y.regs 1) ∧
    readLE y.mem (y.regs 3 + 24) 8 = btcdAMD64ShaWriteBase ∧
    Codec.encode (TxRead.body y.mem (y.regs 0)) ++
      Codec.encode (UInt32.ofBitVec ((readLE y.mem (y.regs 4 + 56) 4).truncate 32)) =
      Sighash.legacyPreimage (keyHashCode hash signature.data) tx.body i method.toUInt32

/-- Every earlier choice of private stack leads to the call with one
initialized channel and the original signing preimage. -/
theorem xLegacyPool (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyPool tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyEncoder bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyEncoder XEncoderThrough at path
  unfold XLegacyPool XPoolThrough XEncoderThrough
  apply XCallbackThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry start copy ready writer _
    ⟨y, enc, _, _, _, _, _, init, methodAt, _, message⟩
  have images := enc.images writer site cut exit entry start copy ready unlock size
  exact ⟨y, enc, images, images.channel, images.initialized, images.selectRecv.1,
    images.selectRecv.2.1, init, methodAt, message⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyPool_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyPool tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyPool (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
