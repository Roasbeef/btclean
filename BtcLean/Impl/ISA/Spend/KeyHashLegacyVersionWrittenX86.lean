import BtcLean.Impl.ISA.X86.EngineWitnessSigningStreamWritten
import BtcLean.Impl.ISA.Spend.KeyHashLegacyVersionX86

/-!
  # The first four bytes in the signing stream

  Checked claims:
  * The measured version slice supplies the stream input under
    the scoped SHA writer model. The caller resumes at +139.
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

/-- The original version request precedes the arbitrary private
stack choice. The reply and resumed caller share one returned state. -/
def XWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XVersionThrough tx i input hash signature key method verdict fun ptr w g x q d =>
    ShaWriteRequest (hashAccess permissions) (btcdAMD64TxEncodeBodyBase + 139)
      [] (Codec.encode tx.body.version) d ∧
    ∀ scratch, ∃ t, ShaWriteGrant scratch (btcdAMD64TxEncodeBodyBase + 139)
      [] (Codec.encode tx.body.version) d t ∧
      VersionWritten method tx.body.version q t ∧ next ptr w g x q t

/-- The version is the first four bytes in the live SHA stream.
The digest is only that of the prefix at this stage. -/
def XLegacyVersionWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ t =>
    t.pc = btcdAMD64TxEncodeBodyBase + 139 ∧ t.regs 0 = 4 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0 ∧
    ShaReply.argument t.mem SerializerChannel.buffer 4 = Codec.encode tx.body.version ∧
    readLE t.mem (hashPtr + 96) 8 = 4 ∧ readLE t.mem (hashPtr + 104) 8 = 4 ∧
    ShaStream.finish t.mem hashPtr = Sha256.sha256 (Codec.encode tx.body.version)

/-- The scoped Write model accepts each reached request, appends
the selected version and leaves both counts at four in the same caller. -/
theorem xLegacyVersionWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyVersionWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyVersion bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyVersion XVersionThrough at path
  unfold XLegacyVersionWritten XWrittenThrough XVersionThrough
  apply XBodyThrough.advance path
  rintro _ _ _ _ _ _ _ _ ⟨d, state, _⟩
  refine ⟨d, state, state.request, ?_⟩
  intro scratch
  obtain ⟨t, reply, done⟩ := state.written scratch
  have size : (Codec.encode tx.body.version).length = 4 := encodeBitVecLE_length _ _
  refine ⟨t, reply, done, done.pc, done.result.1, done.result.2.1, done.result.2.2,
    done.source, ?_, ?_, done.stream.finish⟩
  · rw [done.stream.used, Sha256.pending_length, size]
    rfl
  rw [done.stream.total, size]
  rfl

/-- This result also follows under block weight and membership. -/
theorem xLegacyVersionWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyVersionWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyVersionWritten
    (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
