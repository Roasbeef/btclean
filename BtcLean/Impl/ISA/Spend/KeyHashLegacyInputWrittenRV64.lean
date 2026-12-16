import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireRecord
import BtcLean.Impl.ISA.Spend.KeyHashLegacyScriptLengthRV64

/-!
  # The RV64 encoder after the first effective input

  Checked claims:
  * Each of the five measured field writes admits every private stack choice.
  * The receiver gets the entire first encoded input in order.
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

/-- On the same caller and effective vector, the five checked fields
and the linked return are retained for every SHA stack choice. -/
def RVInputWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVInputWriterThrough tx i input hash signature key method verdict fun ptr w b x d s =>
    ∀ privateStack, ∃ z, InputWritten x.mem tx i hash signature.data method ptr 0 privateStack s z ∧
      next ptr w b x d z

/-- The actual input writer returns to the body with both error words
nil and precisely one full effective input after the version and count. -/
def RVLegacyInputWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVInputWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ z =>
    z.pc = btcdRV64TxEncodeBodyBase + 350 ∧ z.regs 10 = 0 ∧ z.regs 11 = 0 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ∃ active : 0 < body.inputs.val.length,
        ShaStream.At z.mem hashPtr (SerializerInputs.bytes body 0 ++ Codec.encode
          (body.inputs.val[0]'active))

/-- The header, count, previous hash, output index, counted script and
sequence reach the SHA stream through the actual first helper call. -/
theorem rvLegacyInputWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyInputWriter bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyInputWriter at path
  unfold RVLegacyInputWritten RVInputWrittenThrough
  apply RVInputWriterThrough.advance path
  intro ptr w b x d s inv _ privateStack
  obtain ⟨z, done⟩ := inv.write privateStack
  refine ⟨z, done, done.returned.pc, done.returned.result.1, done.returned.result.2,
    size, inv.held.active, ?_⟩
  have stream := done.returned.ready.stream
  rw [SerializerInputs.step done.start.held.active] at stream
  exact stream

/-- A block weight bound suffices for the complete first input write. -/
theorem rvLegacyInputWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyInputWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
