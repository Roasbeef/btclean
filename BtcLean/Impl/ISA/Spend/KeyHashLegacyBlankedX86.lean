import BtcLean.Impl.ISA.X86.EngineWitnessSigningBlankExit
import BtcLean.Impl.ISA.Spend.KeyHashLegacyModeX86

/-!
  # The selected transaction after output editing

  Checked claims:
  * SINGLE blanks exactly the outputs preceding the selected input
    index. Both other paths preserve every output record.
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

/-- Each previous response choice leads through the full blanking pass
before either sequence loop, or directly to input slicing. -/
def XBlankedThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XModeThrough tx i input hash signature key method verdict fun ptr a b z y =>
    ∃ space : TxCopy.Buffers permissions tx.body, ∃ u w,
      X86.CheckedTrace space.outputs.grant y u ∧ X86.CheckedTrace permissions u w ∧
      SigningWork tx.body i method ptr (keyHashCode hash signature.data).length z
        0 (TxCopy.blankCount i method.toUInt32) w ∧
      SigningSequenceChoice tx.body method w ∧ next ptr a b z w

/-- The shortened output slice retains all amounts and scripts except
for the blank prefix prescribed by SINGLE. -/
def XLegacyBlanked (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XBlankedThrough tx i input hash signature key method verdict fun _ _ _ _ _ => True

/-- Every ordinary caller reaches the input-slice test or its real
sequence-loop entry with exactly the prescribed output edits. -/
theorem xLegacyBlanked (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyBlanked tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have mode := xLegacyMode bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyMode XModeThrough at mode
  unfold XLegacyBlanked XBlankedThrough XModeThrough
  apply XScriptsThrough.advance mode
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ entry start copy _ _ _ _ _ _ ⟨y, run, work, choice, _⟩
  obtain ⟨u, w, path, test, final, ready⟩ := work.blanked entry start copy regular choice
  exact ⟨y, run, work, choice, entry.space, u, w, path, test, final, ready, trivial⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyBlanked_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyBlanked tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyBlanked (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
