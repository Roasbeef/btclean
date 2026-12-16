import BtcLean.Impl.ISA.Spend.KeyHashLegacyTagWriterX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireMessage

/-!
  # The complete x86-64 legacy signing preimage

  Checked claims:
  * The original signing callback returns to the driver with the selected legacy preimage.
  * Finishing the receiver and hashing the result mathematically gives the signature digest.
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

/-- Any continuation receives the linked method write after both
checked method returns and under the same earlier replies. -/
theorem XTagWriterThrough.advance {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XTagWriterThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q z t : X86.State}
      {done : BodyReturned tx i hash signature.data method ptr q z},
      TagWriter q.mem (hashAccess done.ctx.space.outputs.grant) method
        (Codec.encode done.ctx.effective) t →
      P ptr w g x q z done t → Q ptr w g x q z done t) :
    XTagWriterThrough tx i input hash signature key method verdict Q := by
  unfold XTagWriterThrough at path ⊢
  apply XTagMethodThrough.advance path
  intro ptr w g x q z k done _ tail
  obtain ⟨s, u, v, t, run, ret, back, send, call, fs, rest⟩ := tail
  exact ⟨s, u, v, t, run, ret, back, send, call, fs, more call rest⟩

/-- The writer appends the method to the measured transaction stream.
Each choice of its private stack reaches the actual callback return. -/
def XMessageThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop) : Prop :=
  XTagWriterThrough tx i input hash signature key method verdict fun ptr w g x q z done t =>
    let access := hashAccess done.ctx.space.outputs.grant
    let link := btcdAMD64BinaryWriteBase + 215
    let prior := Codec.encode done.ctx.effective
    ShaWriteRequest access link prior (Codec.encode method.toUInt32) t ∧
    ∀ scratch, ∃ u s v,
      ShaWriteGrant scratch link prior (Codec.encode method.toUInt32) t u ∧
      X86.Returns access u (· = s) ∧ X86.Returns access s (· = v) ∧
      MessageReady q.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
        tx.body i method.toUInt32) v ∧ v.fsBase = t.fsBase ∧ next ptr w g x q z done v

/-- The driver regains control with nil error and the exact signing preimage.
The mathematical digest here precedes both subsequent machine calls. -/
def XLegacyMessage (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XMessageThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ _ v =>
    v.pc = btcdAMD64DoubleHashRawBase + 165 ∧ v.regs 0 = 0 ∧ v.regs 3 = 0 ∧
    let code := keyHashCode hash signature.data
    let ptr := readLE v.mem (v.regs 4 + 88) 8
    ShaStream.At v.mem ptr (Sighash.legacyPreimage code tx.body i method.toUInt32) ∧
      Sha256.sha256 (ShaStream.finish v.mem ptr) = (Sighash.legacy code tx i method.toUInt32).val

/-- The checked serializer and its actual method write lead to a
receiver for the independent preimage at the original driver return. -/
theorem xLegacyMessage (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyMessage tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyTagWriter bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyTagWriter at path
  unfold XLegacyMessage XMessageThrough
  apply XTagWriterThrough.advance path
  intro ptr w g x q z t done call _
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have req := call.request done.ctx.space done.methodRoom
  refine ⟨req, fun scratch => ?_⟩
  obtain ⟨u, reply⟩ := req.grant scratch
  obtain ⟨s, v, back, ret, state, fs⟩ := call.message done valid regular reply
  exact ⟨u, s, v, reply, back, ret, state, fs, state.pc, state.nil.1, state.nil.2,
    state.digest valid regular⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyMessage_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyMessage tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyMessage (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
