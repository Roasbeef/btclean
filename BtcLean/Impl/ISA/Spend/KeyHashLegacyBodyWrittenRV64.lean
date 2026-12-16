import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireLockUpdate
import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputsWrittenRV64

/-!
  # The measured RV64 serializer body in the SHA receiver

  Checked claims:
  * The stream agrees with the independent edited transaction codec.
  * The nil error returns to TxEncode with the deferred release intact.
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

/-- The measured output exit remains available for every invocation
of the continuation, including the empty-vector case. -/
theorem RVOutputsWrittenThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVOutputsWrittenThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d u : State},
      OutputsComplete x.mem tx i hash signature.data method ptr u →
      P ptr w b x d u → Q ptr w b x d u) :
    RVOutputsWrittenThrough tx i input hash signature key method verdict Q := by
  unfold RVOutputsWrittenThrough at path ⊢
  apply RVOutputWriterThrough.advance path
  intro ptr w b x d t cursor children choices
  obtain ⟨u, walk, done, rest⟩ := children choices
  exact ⟨u, walk, done, more done rest⟩

/-- A final caller-selected scratch area is used for the four lock-time
bytes before returning to the outer serializer. -/
def RVBodyWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVOutputsWrittenThrough tx i input hash signature key method verdict fun ptr w b x d s =>
    ∀ scratch, ∃ v, BodyUpdate x.mem tx i hash signature.data method ptr scratch s v ∧
      BodyReturned x.mem tx i hash signature.data method ptr v ∧ next ptr w b x d v

/-- At the real return PC the digest holds the whole independently
encoded signing body, and the two error words are both nil. -/
def RVLegacyBodyWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVBodyWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdRV64TxEncodeBase + 202 ∧ v.regs 10 = 0 ∧ v.regs 11 = 0 ∧
    ActiveDefer v.mem ∧ ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ShaStream.At v.mem hashPtr (Codec.encode body)

/-- The regular legacy path reaches the outer serializer from the
actual body return with the complete signing body in the SHA stream. -/
theorem rvLegacyBodyWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyBodyWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyOutputsWritten bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyOutputsWritten at path
  unfold RVLegacyBodyWritten RVBodyWrittenThrough
  apply RVOutputsWrittenThrough.advance path
  intro ptr w b x d s done _ scratch
  obtain ⟨v, path, state⟩ := done.transmit scratch
  exact ⟨v, path, state, state.pc, state.result.1, state.result.2, state.ctx.active,
    size, state.ready.stream⟩

/-- Block membership and weight suffice for the same body encoding. -/
theorem rvLegacyBodyWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyBodyWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyBodyWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
