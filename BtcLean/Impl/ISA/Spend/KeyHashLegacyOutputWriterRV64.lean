import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputEnd
import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputCountRV64

/-!
  # The first RV64 output or the empty-vector exit

  Checked claims:
  * The actual loop starts at index zero after the count response.
  * A nonempty vector reaches the first measured output call.
  * An empty vector reaches the witness check immediately.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer

variable {method : UInt8} {verdict : Bool}

open BtcLean.Serialize BtcLean.Impl.ISA.RV64

/-- Keep the measured output count and the complete input prefix
available to the next proof for every earlier stack choice. -/
theorem RVOutputCountThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVOutputCountThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d u v : State} {scratch : Memory},
      OutputCountSent x.mem tx i hash signature.data method ptr scratch u v →
      P ptr w b x d v → Q ptr w b x d v) :
    RVOutputCountThrough tx i input hash signature key method verdict Q := by
  unfold RVOutputCountThrough at path ⊢
  apply RVInputsWrittenThrough.advance path
  intro ptr w b x d u _ next scratch
  obtain ⟨v, sent, rest⟩ := next scratch
  exact ⟨v, sent, more sent rest⟩

/-- The loop starts at the actual zero cursor reached after the count. -/
def RVOutputWriterThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVOutputCountThrough tx i input hash signature key method verdict fun ptr w b x d v =>
    ∃ t, CheckedTrace permissions v t ∧
      OutputCursor x.mem tx i hash signature.data method ptr 0 t ∧ next ptr w b x d t

/-- The first comparison reaches either the empty-vector exit or the
first call with the actual amount and script header in the selected row. -/
def RVLegacyOutputWriter (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVOutputWriterThrough tx i input hash signature key method verdict fun ptr _ _ x _ t =>
    ∃ cursor : OutputCursor x.mem tx i hash signature.data method ptr 0 t,
      ∃ u, CheckedTrace cursor.ctx.space.outputs.grant t u ∧
        ((outputCount tx.body i method = 0 ∧
          OutputsComplete x.mem tx i hash signature.data method ptr u) ∨
        (0 < outputCount tx.body i method ∧
          ∃ call : OutputInvocation x.mem tx i hash signature.data method ptr 0 u,
            Text.Mapped u.pc btcdRV64WriteTxOutBuf u.mem ∧
            u.regs 1 = btcdRV64TxEncodeBodyBase + 464 ∧
            let item := call.held.ctx.effective.outputs.val[0]'call.held.active
            readLE u.mem (u.regs 14) 8 = item.value.toBitVec ∧
            readLE u.mem (u.regs 14 + 16) 8 = word item.scriptPubKey.code.val.length ∧
            ShaReply.argument u.mem (readLE u.mem (u.regs 14 + 8) 8)
              (readLE u.mem (u.regs 14 + 16) 8) = item.scriptPubKey.code.val))

/-- Every regular legacy signing path checks the output count before
using the first row, including NONE and empty original output lists. -/
theorem rvLegacyOutputWriter (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputWriter tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyOutputCount bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyOutputCount at path
  unfold RVLegacyOutputWriter RVOutputWriterThrough
  apply RVOutputCountThrough.advance path
  intro ptr w b x d u v scratch sent _
  obtain ⟨t, first, cursor⟩ := sent.start
  refine ⟨t, first, cursor, cursor, ?_⟩
  rcases Nat.eq_zero_or_pos (outputCount tx.body i method) with empty | active
  · obtain ⟨a, run, exit⟩ := cursor.exit empty.symm
    exact ⟨a, run, .inl ⟨empty, exit⟩⟩
  obtain ⟨a, run, inv⟩ := cursor.invoke active
  obtain ⟨amount, len, _, bytes, _⟩ := inv.fields
  exact ⟨a, run, .inr ⟨active, inv, inv.loaded, inv.link, amount, len, bytes⟩⟩

/-- The block weight bound suffices for the same output branch. -/
theorem rvLegacyOutputWriter_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputWriter tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyOutputWriter (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
