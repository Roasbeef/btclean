import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputWriterX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireAmountWritten

/-!
  # The first x86-64 output amount in SHA

  Checked claims:
  * The empty table skips the entire writer call.
  * Every active first output contributes its eight-byte amount to the stream.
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

/-- Extend the reached output cursor without changing any earlier choice. -/
theorem XOutputWriterThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XOutputWriterThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q s : X86.State},
      OutputCursor tx i hash signature.data method ptr q 0 s →
      P ptr w g x q s → Q ptr w g x q s) :
    XOutputWriterThrough tx i input hash signature key method verdict Q := by
  unfold XOutputWriterThrough at path ⊢
  apply XOutputCountThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ ⟨s, start, cur, rest⟩
  exact ⟨s, start, cur, more cur rest⟩

/-- Every nonempty output table reaches the first amount write and
the checked response. The empty case reaches the exit instead. -/
def XOutputAmountThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XOutputWriterThrough tx i input hash signature key method verdict fun ptr w g x q s =>
    ∃ cur : OutputCursor tx i hash signature.data method ptr q 0 s,
      ∃ t, X86.CheckedTrace (hashAccess cur.ctx.space.outputs.grant) s t ∧
        ((cur.ctx.effective.outputs.val.length = 0 ∧
          OutputsComplete tx i hash signature.data method ptr q t) ∨
        (0 < cur.ctx.effective.outputs.val.length ∧ ∀ scratch,
          ∃ v, AmountUpdate tx i hash signature.data method ptr q 0 scratch t v ∧
            AmountWritten tx i hash signature.data method ptr q 0 v ∧ next ptr w g x q v))

/-- The first active amount reaches the digest from its actual output record. -/
def XLegacyOutputAmount (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XOutputAmountThrough tx i input hash signature key method verdict fun ptr _ _ _ q v =>
    v.pc = btcdAMD64WriteTxOutBufBase + 109 ∧ v.regs 0 = 8 ∧ v.regs 3 = 0 ∧ v.regs 1 = 0 ∧
    ∃ sent : AmountWritten tx i hash signature.data method ptr q 0 v,
      ShaStream.At v.mem hashPtr (SerializerOutputs.bytes sent.held.ctx.effective 0 ++
        Codec.encode sent.held.item.value)

/-- For every scratch choice, an active first output reaches the observed
SHA write of the entire little-endian amount. -/
theorem xLegacyOutputAmount (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputAmount tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyOutputWriter bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyOutputWriter at path
  unfold XLegacyOutputAmount XOutputAmountThrough
  apply XOutputWriterThrough.advance path
  intro ptr w g x q s _ rest
  obtain ⟨cur, t, run, done | ⟨active, inv, _⟩⟩ := rest
  · exact ⟨cur, t, run, .inl done⟩
  refine ⟨cur, t, run, .inr ⟨active, ?_⟩⟩
  intro scratch
  obtain ⟨v, update, sent⟩ := inv.transmitAmount scratch
  exact ⟨v, update, sent, sent.pc, sent.result.1, sent.result.2.1, sent.result.2.2,
    sent, sent.live.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyOutputAmount_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputAmount tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyOutputAmount (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
