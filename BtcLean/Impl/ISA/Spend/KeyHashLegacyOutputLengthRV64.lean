import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputCounted
import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputAmountRV64

/-!
  # The first RV64 output amount and script length

  Checked claims:
  * The same output supplies its amount and script length in order.
  * The empty path retains its immediate exit without a row read.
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

/-- Each first output reaches the measured length return, with
independent SHA scratch for the amount and length calls. -/
def RVLegacyOutputLength (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVOutputWriterThrough tx i input hash signature key method verdict fun ptr _ _ x _ t =>
    ∃ cursor : OutputCursor x.mem tx i hash signature.data method ptr 0 t,
      ∃ u, CheckedTrace cursor.ctx.space.outputs.grant t u ∧
        ((outputCount tx.body i method = 0 ∧
          OutputsComplete x.mem tx i hash signature.data method ptr u) ∨
        (0 < outputCount tx.body i method ∧
          ∀ first second, ∃ v z, AmountUpdate x.mem tx i hash signature.data method ptr 0
            first u v ∧
            OutputLengthUpdate x.mem tx i hash signature.data method ptr 0 second v z ∧
            ∃ sent : OutputCounted x.mem tx i hash signature.data method ptr 0 z,
              z.pc = btcdRV64WriteVarBytesBufBase + 86 ∧
              ShaStream.At z.mem hashPtr
                (SerializerOutputs.bytes sent.held.ctx.effective 0 ++
                  Codec.encode sent.held.item.value ++ CompactSize.encode
                    (UInt64.ofNat sent.held.item.scriptPubKey.code.val.length))))

/-- Whenever a row exists, the signing stream includes the actual
amount and the CompactSize length of the corresponding script. -/
theorem rvLegacyOutputLength (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputLength tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyOutputAmount bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyOutputAmount at path
  unfold RVLegacyOutputLength
  apply RVOutputWriterThrough.advance path
  intro ptr w b x d t cursor rest
  obtain ⟨cur, u, run, done | ⟨active, send⟩⟩ := rest
  · exact ⟨cur, u, run, .inl done⟩
  refine ⟨cur, u, run, .inr ⟨active, ?_⟩⟩
  intro first second
  obtain ⟨v, amount, state, _⟩ := send first
  obtain ⟨z, update, sent⟩ := state.transmitLength second
  exact ⟨v, z, amount, update, sent, sent.returned.1, sent.live.ready.stream⟩

/-- Block membership and weight suffice for the same script length path. -/
theorem rvLegacyOutputLength_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputLength tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyOutputLength (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
