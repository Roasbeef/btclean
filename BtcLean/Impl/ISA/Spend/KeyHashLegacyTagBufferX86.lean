import BtcLean.Impl.ISA.Spend.KeyHashLegacyTagCallX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagReady

/-!
  # The x86-64 signing-method slice

  Checked claims:
  * The measured uint32 type follows the size table and returns four.
  * The linked request admits every private scratch with all earlier SHA input intact.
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

/-- Extend the reached binary writer call under the actual caller. -/
theorem XTagCallThrough.advance {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XTagCallThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q z s : X86.State}
      {done : BodyReturned tx i hash signature.data method ptr q z},
      TagEntry q.mem method (Codec.encode done.ctx.effective) s →
      P ptr w g x q z done s → Q ptr w g x q z done s) :
    XTagCallThrough tx i input hash signature key method verdict Q := by
  unfold XTagCallThrough at path ⊢
  apply XReleasedThrough.advance path
  intro ptr w g x q z v done _ tail
  obtain ⟨s, trace, entry, fs, rest⟩ := tail
  exact ⟨s, trace, entry, fs, more entry rest⟩

/-- The writer measures the actual encoded size and requests the
resulting slice. The allocator has an independent private stack. -/
def XTagBufferThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop) : Prop :=
  XTagCallThrough tx i input hash signature key method verdict fun ptr w g x q z done s =>
    let access := hashAccess done.ctx.space.outputs.grant
    let prior := Codec.encode done.ctx.effective
    ∃ a u v k, X86.CheckedTrace access s a ∧ TagSize q.mem method prior a ∧
      X86.CheckedTrace access a u ∧ X86.Returns access u (· = v)
      ∧ TagMeasured q.mem method prior v ∧
      X86.CheckedTrace access v k ∧ TagRequest q.mem method prior k ∧ k.fsBase = s.fsBase ∧
      ∀ scratch, ∃ b, TagGrant access scratch k b ∧ TagReady q.mem access method prior b ∧
        b.fsBase = k.fsBase ∧ next ptr w g x q z done b

/-- The selected transaction supplies the original hash prefix at
the binary writer's +124 return. All four granted bytes are zero. -/
def XLegacyTagBuffer (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XTagBufferThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ done b =>
    b.pc = btcdAMD64BinaryWriteBase + 124 ∧ b.regs 0 = tagPtr ∧
    readLE b.mem (tagSP + 80) 8 = 4 ∧
    (∀ j : Nat, j < 4 → b.mem (b.regs 0 + word j) = 0) ∧
    ShaStream.At b.mem hashPtr (Codec.encode done.ctx.effective)

/-- The selected writer computes size four from the reached type
and descriptor cell, and every allocator response supplies a separate
zeroed slice while preserving all the earlier transaction bytes. -/
theorem xLegacyTagBuffer (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTagBuffer tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyTagCall bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyTagCall at path
  unfold XLegacyTagBuffer XTagBufferThrough
  apply XTagCallThrough.advance path
  intro ptr w g x q z s done entry _
  have space := done.ctx.space
  obtain ⟨a, call, query, seg⟩ := entry.query space
  obtain ⟨u, v, jump, ret, measured, fs⟩ := query.measure space
  obtain ⟨k, steps, req, restored⟩ := measured.request space
  refine ⟨a, u, v, k, call, query, jump, ret, measured, steps, req,
    restored.trans (fs.trans seg), ?_⟩
  intro scratch
  obtain ⟨b, grant⟩ := req.grant (wirePrior space) scratch
  obtain ⟨ready, kept⟩ := grant.resumeAt req
  exact ⟨b, grant, ready, kept, ready.pc, ready.ptr, ready.saved,
    by rw [ready.ptr]; exact grant.zero, ready.data.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyTagBuffer_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTagBuffer tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyTagBuffer (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
