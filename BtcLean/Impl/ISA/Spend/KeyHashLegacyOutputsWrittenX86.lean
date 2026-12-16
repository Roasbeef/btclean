import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputLengthX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutputWalk

/-!
  # Both effective x86-64 transaction vectors

  Checked claims:
  * Every output contributes its measured amount, script count and complete script.
  * The actual exit has the independent encoding of version and both counted vectors.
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

/-- Every reached output cursor starts a finite checked trace. The
private stack may vary by output and by individual field. -/
def XOutputsWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XOutputWriterThrough tx i input hash signature key method verdict fun ptr w g x q s =>
    ∀ choices, ∃ u, OutputWalk tx i hash signature.data method ptr q choices 0 s u ∧
      OutputsComplete tx i hash signature.data method ptr q u ∧ next ptr w g x q u

/-- The actual output exit has all transaction fields except the lock time. -/
def XLegacyOutputsWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XOutputsWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ u =>
    u.pc = btcdAMD64TxEncodeBodyBase + 690 ∧ u.regs 0 = u.regs 12 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ShaStream.At u.mem hashPtr
        (Codec.encode body.version ++ Codec.encode body.inputs ++ Codec.encode body.outputs)

/-- The output loop reaches the actual witness test with SHA holding
the version, every effective input and every effective output. -/
theorem xLegacyOutputsWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputsWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyOutputWriter bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyOutputWriter at path
  unfold XLegacyOutputsWritten XOutputsWrittenThrough
  apply XOutputWriterThrough.advance path
  intro ptr w g x q s cur _ choices
  obtain ⟨u, steps, done⟩ := cur.walk choices
  refine ⟨u, steps, done, done.pc, done.endIndex.2, size, ?_⟩
  change ShaStream.At u.mem hashPtr (Codec.encode done.ctx.effective.version ++
    Codec.encode done.ctx.effective.inputs ++ Codec.encode done.ctx.effective.outputs)
  have complete := done.ready.stream
  rw [SerializerOutputs.bytes, List.take_length, List.append_assoc
    (Codec.encode done.ctx.effective.version ++ Codec.encode done.ctx.effective.inputs)] at complete
  exact complete

/-- This result also follows under block weight and membership. -/
theorem xLegacyOutputsWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputsWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyOutputsWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
