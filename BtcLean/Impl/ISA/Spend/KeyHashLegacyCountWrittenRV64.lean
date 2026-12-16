import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactInput
import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputCountRV64

/-!
  # The RV64 input count reaches the live signing stream

  Checked claims:
  * The actual CompactSize update returns nil through the saved serializer link.
  * Every stack choice retains the effective count directly after the version.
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

open BtcLean.Serialize

/-- Every reached count call can continue with its measured operands,
transaction data and live receiver. -/
theorem RVInputCountThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVInputCountThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d u v : State},
      InputCountCall (inputCount tx.body method) u v →
      WireBody x.mem tx i hash signature.data method ptr v.mem →
      WireWriter v.mem (Codec.encode tx.body.version) →
      P ptr w b x d v → Q ptr w b x d v) :
    RVInputCountThrough tx i input hash signature key method verdict Q := by
  unfold RVInputCountThrough at path ⊢
  apply RVVersionWrittenThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨v, call, ctx, ready, rest⟩
  exact ⟨v, call, ctx, ready, more call ctx ready rest⟩

/-- The reached count transmission retains the edited transaction
and the updated stream under every private stack choice. -/
def RVCountWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVInputCountThrough tx i input hash signature key method verdict fun ptr w b x d t =>
    ∀ scratch, ∃ v, CompactUpdate scratch (Codec.encode tx.body.version) inputCountSP
        (btcdRV64TxEncodeBodyBase + 258) (inputCount tx.body method) t v ∧
      WireBody x.mem tx i hash signature.data method ptr v.mem ∧
      WireWriter v.mem (countStream tx.body method) ∧ next ptr w b x d v

/-- The input count has been appended to the version in the same
receiver. Its value is the size of the independently modified list. -/
def RVLegacyCountWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVCountWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdRV64TxEncodeBodyBase + 258 ∧ v.regs 10 = 0 ∧ v.regs 11 = 0 ∧
    ∃ size : hash.length = 20, ShaStream.At v.mem hashPtr
      (Codec.encode tx.body.version ++ CompactSize.encode (UInt64.ofNat
        (LegacySigning.modified tx.body i
          (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32).inputs.val.length))

/-- The checked count path writes the effective length after the
version word and returns through the measured serializer link. -/
theorem rvLegacyCountWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyCountWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyInputCount bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyInputCount at path
  unfold RVLegacyCountWritten RVCountWrittenThrough
  apply RVInputCountThrough.advance path
  intro ptr w b x d u t call ctx ready _ scratch
  obtain ⟨v, run, after, live⟩ := call.transmit ctx bounds ready scratch
  obtain ⟨pc, _, _, nil⟩ := run.returned
  refine ⟨v, run, after, live, pc, nil.1, nil.2, size, ?_⟩
  have stream := live.stream
  rw [countStream, inputCount_eq ctx.data.valid
    (LegacyInputs.keyHashScript hash signature.data size)] at stream
  exact stream

/-- Block weight bounds the effective input list for the same count update. -/
theorem rvLegacyCountWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyCountWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyCountWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
