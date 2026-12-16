import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInputsEnd
import BtcLean.Impl.ISA.Spend.KeyHashLegacyCountWrittenRV64

/-!
  # The first effective input in the RV64 signing encoder

  Checked claims:
  * The checked count return reaches a nonempty input slice.
  * The linked writer receives the measured first row and its script bytes.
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

/-- Extend the same completed CompactSize update under every reply. -/
theorem RVCountWrittenThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVCountWrittenThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d t v : State} {scratch : Memory},
      CompactUpdate scratch (Codec.encode tx.body.version) inputCountSP
        (btcdRV64TxEncodeBodyBase + 258) (inputCount tx.body method) t v →
      WireBody x.mem tx i hash signature.data method ptr v.mem →
      WireWriter v.mem (countStream tx.body method) →
      P ptr w b x d v → Q ptr w b x d v) :
    RVCountWrittenThrough tx i input hash signature key method verdict Q := by
  unfold RVCountWrittenThrough at path ⊢
  apply RVInputCountThrough.advance path
  intro ptr w b x d u t _ _ _ run scratch
  obtain ⟨v, sent, data, ready, rest⟩ := run scratch
  exact ⟨v, sent, data, ready, more sent data ready rest⟩

/-- The first iteration uses the four restricted allocations from the
transaction copy to load the effective slot and call the input writer. -/
def RVInputWriterThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVCountWrittenThrough tx i input hash signature key method verdict fun ptr w b x d v =>
    ∃ t u, CheckedTrace permissions v t ∧
      ∃ cursor : InputCursor x.mem tx i hash signature.data method ptr 0 t,
        CheckedTrace cursor.ctx.space.outputs.grant t u ∧
        InputInvocation x.mem tx i hash signature.data method ptr 0 u ∧ next ptr w b x d u

/-- The row in x14 holds the first independent signing input. Its
previous hash and actual measured script bytes agree at the call. -/
def RVLegacyInputWriter (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVInputWriterThrough tx i input hash signature key method verdict fun _ _ _ _ _ u =>
    u.pc = btcdRV64WriteTxInBufBase ∧ u.regs 1 = btcdRV64TxEncodeBodyBase + 350 ∧
    Text.Mapped u.pc btcdRV64WriteTxInBuf u.mem ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ∃ active : 0 < body.inputs.val.length,
        let item := body.inputs.val[0]'active
        TxRead.input u.mem (u.regs 14) = item ∧
        ShaReply.argument u.mem (u.regs 14) 32 = item.prevout.txid.val ∧
        ShaReply.argument u.mem (readLE u.mem (u.regs 14 + 40) 8)
          (readLE u.mem (u.regs 14 + 48) 8) = item.scriptSig.code.val

/-- Each signing path reaches the first input call on the actual
effective table. Under ANYONECANPAY this is the selected original row. -/
theorem rvLegacyInputWriter (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputWriter tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyCountWritten bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyCountWritten at path
  unfold RVLegacyInputWriter RVInputWriterThrough
  apply RVCountWrittenThrough.advance path
  intro ptr w b x d t v scratch update ctx ready _
  obtain ⟨a, first, cursor⟩ := update.startInputs ctx ready
  obtain ⟨u, call, inv⟩ := cursor.invoke (inputCount_bounds ctx.data.valid bounds).1
  obtain ⟨id, _, _, program, _⟩ := inv.fields
  refine ⟨a, u, first, cursor, call, inv, inv.pc, inv.link, inv.loaded,
    size, inv.held.active, ?_, id, program⟩
  rw [inv.record]
  exact (inv.held.ctx.indexed inv.held.active).record

/-- The block weight bound suffices for the same measured first row. -/
theorem rvLegacyInputWriter_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputWriter tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyInputWriter (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
