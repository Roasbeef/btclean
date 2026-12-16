import BtcLean.Impl.ISA.RV64.EngineWitnessSigningEncoder
import BtcLean.Impl.ISA.Spend.KeyHashLegacyCallbackRV64

/-!
  # The selected transaction at the RV64 encoder

  Checked claims:
  * The original driver reaches the base encoder at protocol zero.
  * The receiver, spill and writer all refer to the same caller.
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

/-- The transaction encoder runs on the same selected invocation. -/
def RVEncoderThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → Prop) : Prop :=
  RVCallbackThrough tx i input hash signature key method verdict fun ptr w b x f =>
    ∃ g, EncoderAt tx i hash signature.data method ptr x f g ∧ next ptr w b x g

/-- The actual encoder entry carries the writer, independent initial state,
base-encoding arguments and exact legacy message under the independent codec. -/
def RVLegacyEncoder (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVEncoderThrough tx i input hash signature key method verdict fun _ _ _ _ g =>
    g.pc = btcdRV64TxEncodeBase ∧ g.regs 1 = btcdRV64CalcSignatureHashFuncBase + 60 ∧
      g.regs 13 = 0 ∧ g.regs 14 = 1 ∧ WriterWords g.mem (g.regs 11) ∧
      HashInitial g.mem (g.regs 12) ∧ EncoderMessage tx i hash signature.data method g

/-- The callback's actual prologue and checked call reach the encoder
with the selected modified transaction and its measured writer. -/
theorem rvLegacyEncoder (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyEncoder tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyCallback bounds ordered selected spent unlock locking size same passed
    last regular
  unfold RVLegacyCallback RVCallbackThrough at path
  unfold RVLegacyEncoder RVEncoderThrough RVCallbackThrough
  apply RVTableThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry copied ready writer _ state
    ⟨f, start, _⟩
  obtain ⟨g, entered⟩ := start.encoder state writer site cut exit entry copied ready selected rfl
    unlock size regular
  exact ⟨f, start, g, entered, entered.call.pc, entered.call.link, entered.call.mode.1,
    entered.call.mode.2, entered.words, entered.initial, entered.message⟩

/-- A block transaction within the weight limit reaches the same encoder. -/
theorem rvLegacyEncoder_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyEncoder tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyEncoder (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
