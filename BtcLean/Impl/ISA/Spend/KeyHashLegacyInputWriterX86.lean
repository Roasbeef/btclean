import BtcLean.Impl.ISA.Spend.KeyHashLegacyCountWrittenX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningInputsResume

/-!
  # The first x86-64 input writer call

  Checked claims:
  * The first input is fetched from the actual effective header.
  * The five measured wire fields agree with its independent edited record.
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

/-- Advance from every private count response with the reached registers,
the earlier caller and the unmodified array grants. -/
theorem XCountWrittenThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XCountWrittenThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q t d v : X86.State} {scratch : Memory},
      InputCountAt tx.body method q t d →
      CompactUpdate scratch (Codec.encode tx.body.version) inputCountSP
        (btcdAMD64TxEncodeBodyBase + 325) (inputCount tx.body method) d v →
      ∀ ctx : WireBody tx i hash signature.data method ptr q v.mem,
        WireWriter v.mem (SerializerInputs.bytes ctx.effective 0) →
        P ptr w g x q v → Q ptr w g x q v) :
    XCountWrittenThrough tx i input hash signature key method verdict Q := by
  unfold XCountWrittenThrough at path ⊢
  apply XInputCountThrough.advance path
  intro ptr w g x r q t d _ _ _ state children scratch
  obtain ⟨v, run, ctx, ready, rest⟩ := children scratch
  exact ⟨v, run, ctx, ready, more state run ctx ready rest⟩

/-- The checked comparison and table dereference reach the first input
writer under the grants obtained by the earlier transaction copy. -/
def XInputWriterThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XCountWrittenThrough tx i input hash signature key method verdict fun ptr w g x q v =>
    ∃ s u, X86.CheckedTrace (hashAccess permissions) v s ∧
      ∃ cur : InputCursor tx i hash signature.data method ptr q 0 s,
        X86.CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s u ∧
        InputInvocation tx i hash signature.data method ptr q 0 u ∧ next ptr w g x q u

/-- The argument at the linked writer contains the independent input's
outpoint, script header, bytes and sequence after signing edits. -/
def XLegacyInputWriter (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XInputWriterThrough tx i input hash signature key method verdict fun _ _ _ _ _ u =>
    u.pc = btcdAMD64WriteTxInBufBase ∧
    readLE u.mem (u.regs 4) 8 = btcdAMD64TxEncodeBodyBase + 472 ∧
    Text.Mapped u.pc btcdAMD64WriteTxInBuf u.mem ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ∃ active : 0 < body.inputs.val.length,
        let item := body.inputs.val[0]'active
        TxRead.input u.mem (u.regs 6) = item ∧
        ShaReply.argument u.mem (u.regs 6) 32 = item.prevout.txid.val ∧
        (readLE u.mem (u.regs 6 + 32) 4).truncate 32 = item.prevout.vout.toBitVec ∧
        readLE u.mem (u.regs 6 + 48) 8 = word item.scriptSig.code.val.length ∧
        ShaReply.argument u.mem (readLE u.mem (u.regs 6 + 40) 8)
          (readLE u.mem (u.regs 6 + 48) 8) = item.scriptSig.code.val ∧
        (readLE u.mem (u.regs 6 + 88) 4).truncate 32 = item.sequence.toBitVec

/-- The input writer receives the first effective record. With
ANYONECANPAY this is the selected input from the original vector. -/
theorem xLegacyInputWriter (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputWriter tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyCountWritten bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyCountWritten at path
  unfold XLegacyInputWriter XInputWriterThrough
  apply XCountWrittenThrough.advance path
  intro ptr w g x q t d v scratch state run ctx ready _
  obtain ⟨s, start, cur⟩ := state.beginInputs run ctx ready
  obtain ⟨u, go, inv⟩ := cur.send cur.ctx.bounded.1
  refine ⟨s, u, start, cur, go, inv, inv.pc, inv.link, ?_, size,
    inv.held.active, ?_, inv.fields⟩
  · rw [inv.pc]
    exact (SigningSerial.inputMethod inv.ready.linked).1
  rw [inv.record]
  exact (inv.held.ctx.indexed inv.held.active).record

/-- This result also follows under block weight and membership. -/
theorem xLegacyInputWriter_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputWriter tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyInputWriter (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
