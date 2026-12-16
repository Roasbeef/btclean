import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputWrittenX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWalk

/-!
  # The full x86-64 vector of effective signing inputs

  Checked claims:
  * Every effective row completes its five transmissions before the next comparison.
  * The received bytes agree with the independent counted input codec at the output branch.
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

/-- The counted input loop permits a fresh private stack for each of
its five SHA calls at each effective index. -/
def XInputsWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XCountWrittenThrough tx i input hash signature key method verdict fun ptr w g x q v =>
    ∃ s, X86.CheckedTrace (hashAccess permissions) v s ∧
      InputCursor tx i hash signature.data method ptr q 0 s ∧
      ∀ choices, ∃ u, InputWalk tx i hash signature.data method ptr q choices 0 s u ∧
        InputsComplete tx i hash signature.data method ptr q u ∧ next ptr w g x q u

/-- At the output path the stream contains precisely the version
followed by the entire edited and counted vector of inputs. -/
def XLegacyInputsWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XInputsWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ u =>
    u.pc = btcdAMD64TxEncodeBodyBase + 483 ∧ u.regs 0 = u.regs 12 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ShaStream.At u.mem hashPtr (Codec.encode tx.body.version ++ Codec.encode body.inputs)

/-- For every private stack choice, the checked serializer reaches the
output branch with the full effective input vector in the SHA stream. -/
theorem xLegacyInputsWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputsWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyCountWritten bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyCountWritten at path
  unfold XLegacyInputsWritten XInputsWrittenThrough
  apply XCountWrittenThrough.advance path
  intro ptr w g x q t d v scratch state run ctx ready _
  obtain ⟨s, start, cur⟩ := state.beginInputs run ctx ready
  refine ⟨s, start, cur, ?_⟩
  intro choices
  obtain ⟨u, steps, done⟩ := cur.walk choices
  exact ⟨u, steps, done, done.pc, done.endIndex.2, size, done.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyInputsWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputsWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyInputsWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
