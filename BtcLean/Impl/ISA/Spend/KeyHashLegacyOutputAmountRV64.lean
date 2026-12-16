import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireAmountWritten
import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputWriterRV64

/-!
  # The first RV64 output amount or the empty-vector exit

  Checked claims:
  * The empty path retains its immediate exit without a row read.
  * The first measured amount reaches the stream in wire order.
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

/-- The actual loop entry and zero cursor remain available to every
continuation after the measured output count. -/
theorem RVOutputWriterThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVOutputWriterThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d t : State},
      OutputCursor x.mem tx i hash signature.data method ptr 0 t →
      P ptr w b x d t → Q ptr w b x d t) :
    RVOutputWriterThrough tx i input hash signature key method verdict Q := by
  unfold RVOutputWriterThrough at path ⊢
  apply RVOutputCountThrough.advance path
  intro ptr w b x d u v scratch sent next
  obtain ⟨t, run, cursor, rest⟩ := next
  exact ⟨t, run, cursor, more cursor rest⟩

/-- Empty vectors reach the witness test. For every nonempty vector
the active row supplies its actual value to the measured SHA update. -/
def RVLegacyOutputAmount (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVOutputWriterThrough tx i input hash signature key method verdict fun ptr _ _ x _ t =>
    ∃ cursor : OutputCursor x.mem tx i hash signature.data method ptr 0 t,
      ∃ u, CheckedTrace cursor.ctx.space.outputs.grant t u ∧
        ((outputCount tx.body i method = 0 ∧
          OutputsComplete x.mem tx i hash signature.data method ptr u) ∨
        (0 < outputCount tx.body i method ∧
          ∀ scratch, ∃ v, AmountUpdate x.mem tx i hash signature.data method ptr 0 scratch u v ∧
            ∃ sent : AmountWritten x.mem tx i hash signature.data method ptr 0 v,
              v.pc = btcdRV64WriteTxOutBufBase + 168 ∧
              ShaStream.At v.mem hashPtr
                (SerializerOutputs.bytes sent.held.ctx.effective 0 ++
                  Codec.encode sent.held.item.value)))

/-- The first measured amount follows the complete input vector and
output count under each private stack choice whenever a row exists. -/
theorem rvLegacyOutputAmount (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputAmount tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyOutputWriter bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyOutputWriter at path
  unfold RVLegacyOutputAmount
  apply RVOutputWriterThrough.advance path
  intro ptr w b x d t cursor rest
  obtain ⟨cur, u, run, done | ⟨active, inv, _⟩⟩ := rest
  · exact ⟨cur, u, run, .inl done⟩
  refine ⟨cur, u, run, .inr ⟨active, ?_⟩⟩
  intro scratch
  obtain ⟨v, update, sent⟩ := inv.transmitAmount scratch
  exact ⟨v, update, sent, sent.pc, sent.live.ready.stream⟩

/-- Block membership and weight suffice for the first amount path. -/
theorem rvLegacyOutputAmount_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputAmount tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyOutputAmount (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
