import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStreamWritten
import BtcLean.Impl.ISA.Spend.KeyHashLegacyVersionRV64

/-!
  # The first RV64 SHA-256 response to the transaction writer

  Checked claims:
  * The actual version bytes supply the first four stream bytes.
  * Each independent stack choice returns the same two counts and nil error.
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

/-- The first measured writer responds under each private stack choice. -/
def RVVersionWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVVersionThrough tx i input hash signature key method verdict fun ptr w b x d t =>
    ShaWriteRequest (btcdRV64TxEncodeBodyBase + 136) [] (Codec.encode tx.body.version) t ∧
    ∀ scratch, ∃ u,
      ShaWriteGrant scratch (btcdRV64TxEncodeBodyBase + 136) [] (Codec.encode tx.body.version) t u ∧
      VersionWritten x.mem method tx.body.version t u ∧ next ptr w b x d u

/-- The caller sees four bytes and a nil error. Finalizing the
receiver here would give the hash of just the version bytes. -/
def RVLegacyVersionWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVVersionWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ u =>
    u.pc = btcdRV64TxEncodeBodyBase + 136 ∧
    u.regs 10 = 4 ∧ u.regs 11 = 0 ∧ u.regs 12 = 0 ∧
    ShaReply.argument u.mem SerializerChannel.buffer 4 = Codec.encode tx.body.version ∧
    readLE u.mem (hashPtr + 96) 8 = 4 ∧ readLE u.mem (hashPtr + 104) 8 = 4 ∧
    ShaStream.finish u.mem hashPtr = Sha256.sha256 (Codec.encode tx.body.version)

/-- The ordinary selected mode and the actual incoming digest permit
a checked writer response with exactly the version as its stream. -/
theorem rvLegacyVersionWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyVersionWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyVersion bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyVersion RVVersionThrough at path
  unfold RVLegacyVersionWritten RVVersionWrittenThrough RVVersionThrough
  apply RVBodyThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ ⟨t, state, _⟩
  refine ⟨t, state, state.request, ?_⟩
  intro scratch
  obtain ⟨u, grant, done⟩ := state.written scratch
  have len : (Codec.encode tx.body.version).length = 4 := encodeBitVecLE_length _ _
  refine ⟨u, grant, done, done.pc, done.result.1, done.result.2.1, done.result.2.2,
    done.source, ?_, ?_, done.stream.finish⟩
  · rw [done.stream.used, Sha256.pending_length, len]
    rfl
  rw [done.stream.total, len]
  rfl

/-- Block weight supplies the size bounds for the same version response. -/
theorem rvLegacyVersionWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyVersionWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyVersionWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
