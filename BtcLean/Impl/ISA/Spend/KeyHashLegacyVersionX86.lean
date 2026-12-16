import BtcLean.Impl.ISA.X86.EngineWitnessSigningVersionAt
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBodyX86

/-!
  # The first dynamic writer call

  Checked claims:
  * Every selected ordinary body reaches the linked SHA writer
    with exactly the wire encoding of the transaction version.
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

/-- Extend the reached body state without choosing new runtime
responses or changing the copied transaction and its permissions. -/
theorem XBodyThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XBodyThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x r q : X86.State},
      SerializerAt tx i hash signature.data method ptr x r q →
      TxCopy.Buffers permissions tx.body →
      P ptr w g x q → Q ptr w g x q) :
    XBodyThrough tx i input hash signature key method verdict Q := by
  unfold XBodyThrough XScratchThrough XReceiveThrough XPoolThrough XEncoderThrough at path ⊢
  apply XCallbackThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨y, enc, pool, k, ask, replies⟩
  refine ⟨y, enc, pool, k, ask, ?_⟩
  intro first
  obtain ⟨e, a, answer, invoke, grants⟩ := replies first
  refine ⟨e, a, answer, invoke, ?_⟩
  intro second
  obtain ⟨r, fresh, scratch, q, state, space, prior⟩ := grants second
  exact ⟨r, fresh, scratch, q, state, space, more state space prior⟩

/-- The version request extends the reached body under the same
pair of quantified scratch choices. -/
def XVersionThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XBodyThrough tx i input hash signature key method verdict fun ptr w g x q =>
    ∃ d, VersionAt method tx.body.version q d ∧ next ptr w g x q d

/-- The first linked writer receives the actual serialized four-byte
version. Its receiver is the initialized digest from the caller. -/
def XLegacyVersion (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XVersionThrough tx i input hash signature key method verdict fun _ _ _ _ _ d =>
    d.pc = btcdAMD64ShaWriteBase ∧ d.regs 2 = btcdAMD64ShaWriteBase ∧
    Text.Mapped d.pc btcdAMD64ShaWrite d.mem ∧
    readLE d.mem (d.regs 4) 8 = btcdAMD64TxEncodeBodyBase + 139 ∧
    d.regs 3 = SerializerChannel.buffer ∧ d.regs 1 = 4 ∧ d.regs 7 = 8 ∧
    HashInitial d.mem (d.regs 0) ∧
    ShaReply.argument d.mem (d.regs 3) (d.regs 1) = Codec.encode tx.body.version

/-- The same selected transaction, mode and grants lead to
the measured first SHA write with the exact version bytes. -/
theorem xLegacyVersion (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyVersion tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyBody bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyBody at path
  unfold XLegacyVersion XVersionThrough
  apply XBodyThrough.advance path
  intro ptr w g x r q state _ _
  obtain ⟨d, request⟩ := state.version
  have mapped := request.methods.shaWrite.1
  rw [← request.call.pc] at mapped
  refine ⟨d, request, request.call.pc, request.call.target, mapped, ?_,
    request.call.args.2.1, request.call.args.2.2.1, request.call.args.2.2.2,
    request.initial, request.argument⟩
  rw [request.call.caller.1]
  exact request.saved.1

/-- This result also follows under block weight and membership. -/
theorem xLegacyVersion_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyVersion tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyVersion (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
