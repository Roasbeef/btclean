import BtcLean.Impl.ISA.X86.EngineWitnessSigningBodyMessage
import BtcLean.Impl.ISA.Spend.KeyHashLegacyScratchX86

/-!
  # The checked transaction-body call

  Checked claims:
  * The selected receiver and initialized writer enter the base
    transaction encoder with the same scratch slice as the release.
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

/-- Carry both independently quantified replies to the checked body
entry and keep the exact grants available for the body loops. -/
def XBodyThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XScratchThrough tx i input hash signature key method verdict fun ptr w g x r =>
    ∃ q, SerializerAt tx i hash signature.data method ptr x r q ∧
      TxCopy.Buffers permissions tx.body ∧ next ptr w g x q

/-- The body starts in base encoding mode with the actual SHA writer,
the deferred release, and the measured signing message. -/
def XLegacyBody (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XBodyThrough tx i input hash signature key method verdict fun _ _ _ _ q =>
    q.pc = btcdAMD64TxEncodeBodyBase ∧ readLE q.mem (q.regs 4) 8 = btcdAMD64TxEncodeBase + 319 ∧
    Text.Mapped q.pc btcdAMD64TxEncodeBody q.mem ∧
    q.regs 7 = 0 ∧ q.regs 6 = 1 ∧ q.regs 8 = SerializerChannel.buffer ∧
    q.regs 9 = 8 ∧ q.regs 10 = 8 ∧ ActiveDefer q.mem ∧
    readLE q.mem (q.regs 3 + 24) 8 = btcdAMD64ShaWriteBase ∧
    HashInitial q.mem (q.regs 1) ∧ BodyMessage tx i hash signature.data method q

/-- The active encoder and both runtime responses reach the body
on the original transaction after all ordinary signing edits. -/
theorem xLegacyBody (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyBody tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyScratch bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyScratch XScratchThrough XReceiveThrough XPoolThrough XEncoderThrough at path
  unfold XLegacyBody XBodyThrough XScratchThrough XReceiveThrough XPoolThrough XEncoderThrough
  apply XCallbackThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry start copy ready writer callback
    ⟨y, enc, pool, k, ask, replies⟩
  refine ⟨y, enc, pool, k, ask, ?_⟩
  intro first
  obtain ⟨received, alloc, answer, invoke, grants⟩ := replies first
  refine ⟨received, alloc, answer, invoke, ?_⟩
  intro second
  obtain ⟨r, fresh, scratch, _⟩ := grants second
  obtain ⟨q, call⟩ := scratch.invoke
  have frame := (call.frame scratch ask).total enc.frame
  have data := frame.serializerData writer site cut exit entry start copy ready selected unlock size
  have state := call.state scratch ask enc callback data
  have image := (SigningSerial.bodyEncoder state.linked).1
  rw [← call.pc] at image
  exact ⟨r, fresh, scratch, q, state, entry.space, call.pc, state.link, image,
    call.mode.1, call.mode.2, call.slice.1, call.slice.2.1, call.slice.2.2,
    state.active, state.table, state.initial, state.message size regular⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyBody_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyBody tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyBody (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
