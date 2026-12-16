import BtcLean.Impl.ISA.Spend.KeyHashLegacyBodyWrittenX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDeferRequest

/-!
  # The checked x86-64 pool return request

  Checked claims:
  * The body writer retains the full transaction stream and original runtime arguments.
  * The measured deferred release passes the same initialized handle and 8/8 buffer.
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

/-- The returned body and the original encoder entry share
their actual body and all intervening independent reply choices. -/
theorem XBodyWrittenThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XBodyWrittenThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q s : X86.State},
      PatternCode q.mem → BodyReturned tx i hash signature.data method ptr q s →
      P ptr w g x q s → Q ptr w g x q s) :
    XBodyWrittenThrough tx i input hash signature key method verdict Q := by
  unfold XBodyWrittenThrough XOutputsWrittenThrough XOutputWriterThrough
    XOutputCountThrough
    XInputsWrittenThrough XCountWrittenThrough at path ⊢
  apply XInputCountThrough.advance path
  intro ptr w g x r q t d entry _ _ _ children scratch
  obtain ⟨v, sent, ctx, ready, a, start, cur, inputs⟩ := children scratch
  refine ⟨v, sent, ctx, ready, a, start, cur, ?_⟩
  intro inputChoices
  obtain ⟨b, rows, full, count⟩ := inputs inputChoices
  refine ⟨b, rows, full, ?_⟩
  intro countChoice
  obtain ⟨c, update, y, first, cursor, outputs⟩ := count countChoice
  refine ⟨c, update, y, first, cursor, ?_⟩
  intro outputChoices
  obtain ⟨s, records, done, rest⟩ := outputs outputChoices
  refine ⟨s, records, done, ?_⟩
  intro lockChoice
  obtain ⟨z, last, returned, tail⟩ := rest lockChoice
  exact ⟨z, last, returned, more entry.code returned tail⟩

/-- The actual encoder result leads through the saved closure to
the pool return service with the same receiver and all earlier choices. -/
def XDeferThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop) : Prop :=
  XBodyWrittenThrough tx i input hash signature key method verdict fun ptr w g x q z =>
    ∃ done : BodyReturned tx i hash signature.data method ptr q z, ∃ s k,
      let access := hashAccess done.ctx.space.outputs.grant
      let prior := Codec.encode done.ctx.effective
      X86.CheckedTrace access z s ∧ ReleaseEntry q.mem method prior s ∧
      X86.CheckedTrace access s k ∧ ReleaseRequest q.mem method prior k ∧
      k.fsBase = z.fsBase ∧ next ptr w g x q z done k

/-- The private empty channel can receive the exact observed element
at the linked send, with the edited body still in the writer. -/
def XLegacyDefer (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XDeferThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ done k =>
    k.pc = btcdAMD64SelectSendBase ∧ k.regs 3 = releaseSP + 16 ∧
    SerializerChannel.Send k.mem btcdAMD64BinarySerializer
      (k.regs 3) (k.regs 0) none 1 (some SerializerChannel.buffer) ∧
    ShaStream.At k.mem hashPtr (Codec.encode done.ctx.effective)

/-- The actual transaction encoder caller reaches the return of its
private buffer through the linked deferred closure and send request. -/
theorem xLegacyDefer (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyDefer tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyBodyWritten bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyBodyWritten at path
  unfold XLegacyDefer XDeferThrough
  apply XBodyWrittenThrough.advance path
  intro ptr w g x q z code done _
  have prev := wirePrior done.ctx.space
  obtain ⟨s, path, entry, fs⟩ := done.enter code
  obtain ⟨a, start, active, seg⟩ := entry.start prev
  obtain ⟨k, call, sent, tls⟩ := active.request prev
  exact ⟨done, s, k, path, entry, start.trans call, sent, tls.trans (seg.trans fs),
    sent.pc, sent.element, sent.put, sent.data.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyDefer_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyDefer tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyDefer (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
