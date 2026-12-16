import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveState
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPoolX86

/-!
  # The selected encoder requests a buffer

  Checked claims:
  * The original signing path reaches the linked nonblocking receive
    with the initialized channel and a writable nil slice.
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

/-- Continue from the receive on this encoder invocation, keeping
all earlier scratch choices and the copied transaction in scope. -/
def XReceiveThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XPoolThrough tx i input hash signature key method verdict fun ptr w g x y =>
    ∃ k, ReceiveAt method y k ∧ next ptr w g x k

/-- The reached channel request admits the empty-pool response. -/
def XLegacyReceive (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XReceiveThrough tx i input hash signature key method verdict fun _ _ _ _ k =>
    k.pc = btcdAMD64SelectRecvBase ∧ readLE k.mem (k.regs 4) 8 = btcdAMD64TxEncodeBase + 120 ∧
    k.regs 0 = serializerSP + 120 ∧ k.regs 3 = SerializerChannel.channel ∧
    SerializerSlots method k.mem ∧ X86.UserSpan permissions.writable (k.regs 0) 24 ∧
    Text.Mapped btcdAMD64SelectRecvBase btcdAMD64SelectRecv k.mem ∧
    X86.UserSpan (hashAccess permissions).executable btcdAMD64SelectRecvBase
      btcdAMD64SelectRecv.size ∧
    SerializerChannel.Receive k.mem btcdAMD64BinarySerializer (k.regs 0) (k.regs 3) none 0 none

/-- The real argument registers, stack and channel load satisfy
the empty-channel request for each earlier choice of scratch memory. -/
theorem xLegacyReceive (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyReceive tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyPool bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyPool XPoolThrough XEncoderThrough at path
  unfold XLegacyReceive XReceiveThrough XPoolThrough XEncoderThrough
  apply XCallbackThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry start copy ready writer _
    ⟨y, enc, pool, _⟩
  obtain ⟨k, call⟩ := enc.request
  have images := call.code enc writer site cut exit entry start copy ready unlock size
  have atCall := call.state enc pool images
  exact ⟨y, enc, pool, k, atCall, call.pc, call.locals.1, call.dst, call.arg.trans pool.channel,
    atCall.slots, atCall.write, atCall.images.selectRecv.1, atCall.images.selectRecv.2.1,
    atCall.empty⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyReceive_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyReceive tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyReceive (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
