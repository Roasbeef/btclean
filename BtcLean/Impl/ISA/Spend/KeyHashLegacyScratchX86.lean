import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveReady
import BtcLean.Impl.ISA.Spend.KeyHashLegacyReceiveX86

/-!
  # The encoder obtains an eight-byte buffer

  Checked claims:
  * The chosen empty-channel reply leads to a checked allocator
    call. The two private stack areas may independently vary.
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

/-- The two runtime choices remain nested around the checked
branch and allocation call. -/
def XScratchThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XReceiveThrough tx i input hash signature key method verdict fun ptr w g x k =>
    ∀ first, ∃ e a, Received first k e ∧ ScratchCall e a ∧
      ∀ second, ∃ b, ScratchGrant second a b ∧ ScratchAt method k b ∧ next ptr w g x b

/-- The serializer resumes with a zeroed eight-byte backing slice
and all five arguments, earlier link and signing method intact. -/
def XLegacyScratch (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XScratchThrough tx i input hash signature key method verdict fun _ _ _ _ b =>
    b.pc = btcdAMD64TxEncodeBase + 159 ∧ b.regs 0 = SerializerChannel.buffer ∧
    (∀ j, j < 8 → b.mem (b.regs 0 + word j) = 0) ∧ SerializerSlots method b.mem ∧
    readLE b.mem btcdAMD64BinarySerializer 8 = SerializerChannel.channel

/-- The loaded channel, prior selected transaction and encoder
arguments admit the scoped fallback at both private stack choices. -/
theorem xLegacyScratch (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyScratch tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyReceive bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyReceive XReceiveThrough XPoolThrough XEncoderThrough at path
  unfold XLegacyScratch XScratchThrough XReceiveThrough XPoolThrough XEncoderThrough
  apply XCallbackThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨y, enc, pool, k, ask, _⟩
  refine ⟨y, enc, pool, k, ask, ?_⟩
  intro first
  obtain ⟨e, a, reply, call, grant⟩ := ask.allocate first
  refine ⟨e, a, reply, call, ?_⟩
  intro second
  obtain ⟨b, fresh, state⟩ := grant second
  exact ⟨b, fresh, state, state.pc, state.ptr, state.clear, state.slots, state.images.channel⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyScratch_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyScratch tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyScratch (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
