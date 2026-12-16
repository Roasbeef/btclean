import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputCountX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputEnd

/-!
  # The measured x86-64 output table

  Checked claims:
  * An empty effective output vector skips the first row read.
  * An active cursor reaches the output writer with the actual amount and script.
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

/-- Retain the actual count call with its independent stack choice
while continuing from the measured output count return. -/
theorem XOutputCountThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XOutputCountThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q u v : X86.State} {scratch : Memory},
      OutputCountSent tx i hash signature.data method ptr q scratch u v →
      P ptr w g x q v → Q ptr w g x q v) :
    XOutputCountThrough tx i input hash signature key method verdict Q := by
  unfold XOutputCountThrough at path ⊢
  apply XInputsWrittenThrough.advance path
  intro ptr w g x q u _ next scratch
  obtain ⟨v, sent, rest⟩ := next scratch
  exact ⟨v, sent, more sent rest⟩

/-- Each output count return starts the loop with cursor zero. -/
def XOutputWriterThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XOutputCountThrough tx i input hash signature key method verdict fun ptr w g x q v =>
    ∃ s, X86.CheckedTrace (hashAccess permissions) v s ∧
      OutputCursor tx i hash signature.data method ptr q 0 s ∧ next ptr w g x q s

/-- The first checked comparison either exits or reaches the measured
output writer with the original scratch and the effective row. -/
def XLegacyOutputWriter (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XOutputWriterThrough tx i input hash signature key method verdict fun ptr _ _ _ q s =>
    ∃ cur : OutputCursor tx i hash signature.data method ptr q 0 s,
      ∃ t, X86.CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s t ∧
        ((cur.ctx.effective.outputs.val.length = 0 ∧
          OutputsComplete tx i hash signature.data method ptr q t) ∨
        (0 < cur.ctx.effective.outputs.val.length ∧
          ∃ call : OutputInvocation tx i hash signature.data method ptr q 0 t,
            Text.Mapped t.pc btcdAMD64WriteTxOutBuf t.mem ∧
            readLE t.mem (t.regs 4) 8 = btcdAMD64TxEncodeBodyBase + 679 ∧
            let item := call.held.ctx.effective.outputs.val[0]'call.held.active
            readLE t.mem (t.regs 6) 8 = item.value.toBitVec ∧
            readLE t.mem (t.regs 6 + 16) 8 = word item.scriptPubKey.code.val.length ∧
            ShaReply.argument t.mem (readLE t.mem (t.regs 6 + 8) 8)
              (readLE t.mem (t.regs 6 + 16) 8) = item.scriptPubKey.code.val))

/-- The serializer branches on its effective count before the first row
read, including when NONE omits every output. -/
theorem xLegacyOutputWriter (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputWriter tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyOutputCount bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyOutputCount at path
  unfold XLegacyOutputWriter XOutputWriterThrough
  apply XOutputCountThrough.advance path
  intro ptr w g x q u v scratch sent _
  obtain ⟨s, step, cur⟩ := sent.beginOutputs
  refine ⟨s, step, cur, cur, ?_⟩
  rcases Nat.eq_zero_or_pos cur.ctx.effective.outputs.val.length with empty | active
  · obtain ⟨t, run, done⟩ := cur.exit empty.symm
    exact ⟨t, run, .inl ⟨empty, done⟩⟩
  obtain ⟨t, run, inv⟩ := cur.send active
  obtain ⟨amount, len, _, bytes, _⟩ := inv.fields
  refine ⟨t, run, .inr ⟨active, inv, ?_, inv.link, amount, len, bytes⟩⟩
  rw [inv.pc]
  exact (SigningSerial.outputMethod inv.ready.linked).1

/-- This result also follows under block weight and membership. -/
theorem xLegacyOutputWriter_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputWriter tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyOutputWriter (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
