import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireWalk
import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputWrittenRV64

/-!
  # The RV64 signing stream through the entire input vector

  Checked claims:
  * The same reached caller sends every effective signing input in order.
  * The actual output branch inherits exactly the independently encoded prefix.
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

/-- The count return starts the measured input loop. Its checked
execution precedes the continuation for every choice of scratch on
each of the five SHA calls for every input index. -/
def RVInputsWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVCountWrittenThrough tx i input hash signature key method verdict fun ptr w b x d v =>
    ∃ t, CheckedTrace permissions v t ∧
      InputCursor x.mem tx i hash signature.data method ptr 0 t ∧
      ∀ choices, ∃ u, InputWalk x.mem tx i hash signature.data method ptr choices 0 t u ∧
        InputsComplete x.mem tx i hash signature.data method ptr u ∧ next ptr w b x d u

/-- At the actual output branch the running SHA receiver holds the
version and all effective inputs, including their count and scripts. -/
def RVLegacyInputsWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVInputsWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ u =>
    u.pc = btcdRV64TxEncodeBodyBase + 362 ∧ u.regs 5 = signingSP + 72 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      u.regs 8 = word body.inputs.val.length ∧ u.regs 8 = u.regs 7 ∧
      ShaStream.At u.mem hashPtr (Codec.encode tx.body.version ++ Codec.encode body.inputs)

/-- Every regular signing mode reaches the output branch through
the actual loop with the full effective input encoding in the stream. -/
theorem rvLegacyInputsWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputsWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyCountWritten bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyCountWritten at path
  unfold RVLegacyInputsWritten RVInputsWrittenThrough
  apply RVCountWrittenThrough.advance path
  intro ptr w b x d t v scratch update ctx ready _
  obtain ⟨s, first, cursor⟩ := update.startInputs ctx ready
  refine ⟨s, first, cursor, ?_⟩
  intro choices
  obtain ⟨u, walk, done⟩ := cursor.walk (Nat.zero_le _) choices
  exact ⟨u, walk, done, done.pc, done.source, size, done.endIndex.1, done.endIndex.2,
    done.ready.stream⟩

/-- The block weight bound suffices for the same complete input loop. -/
theorem rvLegacyInputsWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputsWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyInputsWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
