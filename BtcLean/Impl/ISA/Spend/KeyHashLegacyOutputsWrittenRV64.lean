import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputWalk
import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutputLengthRV64

/-!
  # The counted RV64 output vector in the signing stream

  Checked claims:
  * Each effective output contributes its own measured amount and script.
  * At the terminal test both counted vectors have reached SHA.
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

/-- The output loop permits three independent private stacks at
each active slot and a separate checked exit on the terminal comparison. -/
def RVOutputsWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVOutputWriterThrough tx i input hash signature key method verdict fun ptr w b x d t =>
    ∀ choices, ∃ u, OutputWalk x.mem tx i hash signature.data method ptr choices 0 t u ∧
      OutputsComplete x.mem tx i hash signature.data method ptr u ∧ next ptr w b x d u

/-- The witness check receives the version and complete, individually
counted input and output vectors under all preceding choices. -/
def RVLegacyOutputsWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVOutputsWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ u =>
    u.pc = btcdRV64TxEncodeBodyBase + 476 ∧ u.regs 5 = signingSP + 72 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      u.regs 8 = word body.outputs.val.length ∧ u.regs 8 = u.regs 7 ∧
      ShaStream.At u.mem hashPtr
        (Codec.encode body.version ++ Codec.encode body.inputs ++ Codec.encode body.outputs)

/-- Every regular legacy signing path sends both edited vectors in
order, with an explicit empty exit when the output count is zero. -/
theorem rvLegacyOutputsWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputsWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyOutputLength bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyOutputLength at path
  unfold RVLegacyOutputsWritten RVOutputsWrittenThrough
  apply RVOutputWriterThrough.advance path
  intro ptr w b x d t cursor _ choices
  obtain ⟨u, walk, done⟩ := cursor.walk (Nat.zero_le _) choices
  refine ⟨u, walk, done, done.pc, done.source, size, done.endIndex.1, done.endIndex.2, ?_⟩
  have stream := done.ready.stream
  rw [SerializerOutputs.bytes, List.take_length, List.append_assoc] at stream
  exact stream

/-- Block membership and weight suffice for both complete vectors. -/
theorem rvLegacyOutputsWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutputsWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyOutputsWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
