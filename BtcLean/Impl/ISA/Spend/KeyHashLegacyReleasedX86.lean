import BtcLean.Impl.ISA.Spend.KeyHashLegacyDeferX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireReleaseReturn

/-!
  # The x86-64 callback after transaction serialization

  Checked claims:
  * Every independent send response uses both actual returns to the signing callback.
  * The measured method and full transaction stream remain available at the nil return.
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

/-- Continue the same reached release request with all the same earlier
writer choices, including the closure and channel arguments. -/
theorem XDeferThrough.advance {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XDeferThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q z k : X86.State}
      {done : BodyReturned tx i hash signature.data method ptr q z},
      ReleaseRequest q.mem method (Codec.encode done.ctx.effective) k →
      P ptr w g x q z done k → Q ptr w g x q z done k) :
    XDeferThrough tx i input hash signature key method verdict Q := by
  unfold XDeferThrough at path ⊢
  apply XBodyWrittenThrough.advance path
  rintro _ _ _ _ _ _ _ _ ⟨done, s, k, path, entry, go, req, fs, tail⟩
  exact ⟨done, s, k, path, entry, go, req, fs, more req tail⟩

/-- The channel service takes an independent private stack and
the two checked returns supply the actual callback state. -/
def XReleasedThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop) : Prop :=
  XDeferThrough tx i input hash signature key method verdict fun ptr w g x q z done k =>
    let access := hashAccess done.ctx.space.outputs.grant
    ∀ scratch, ∃ t u v, Sent access scratch k t ∧ X86.Returns access t (· = u) ∧
      X86.Returns access u (· = v)
      ∧ EncoderReturned q.mem method (Codec.encode done.ctx.effective) v ∧
      v.fsBase = k.fsBase ∧ next ptr w g x q z done v

/-- The callback reached after the release has its original method and
interface, both nil errors and the complete encoded transaction. -/
def XLegacyReleased (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XReleasedThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ done v =>
    v.pc = btcdAMD64CalcSignatureHashFuncBase + 60 ∧ v.regs 0 = 0 ∧ v.regs 3 = 0 ∧
    (readLE v.mem (encodeSP + 56) 4).truncate 32 = method.toUInt32.toBitVec ∧
    CallbackSlots v.mem ∧ ShaStream.At v.mem hashPtr (Codec.encode done.ctx.effective)

/-- The checked release and encoder returns reach the signing callback
with the actual method, live writer, exact encoded body and both errors nil. -/
theorem xLegacyReleased (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyReleased tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyDefer bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyDefer at path
  unfold XLegacyReleased XReleasedThrough
  apply XDeferThrough.advance path
  intro ptr w g x q z k done req _ _ scratch
  obtain ⟨t, u, v, sent, back, ret, state, fs⟩ := req.finish done.ctx.space scratch
  exact ⟨t, u, v, sent, back, ret, state, fs, state.pc, state.result.1, state.result.2,
    state.tag, state.upper, state.data.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyReleased_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyReleased tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyReleased (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
