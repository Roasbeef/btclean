import BtcLean.Impl.ISA.X86.EngineWitnessSigningSequenceExit
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBlankedX86

/-!
  # The selected transaction after sequence editing

  Checked claims:
  * NONE and SINGLE keep the selected sequence and clear all others.
    Remaining methods retain every original input sequence.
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

/-- Each input-slice decision follows the same method, script selection,
blanking pass and measured sequence edits. -/
def XSequencesThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XBlankedThrough tx i input hash signature key method verdict fun ptr a b z w =>
    ∃ space : TxCopy.Buffers permissions tx.body, ∃ v q,
      X86.CheckedTrace space.outputs.grant w v ∧ X86.CheckedTrace permissions v q ∧
      SigningWork tx.body i method ptr (keyHashCode hash signature.data).length z
        (TxCopy.sequenceCount method.toUInt32 tx.body.inputs.val.length)
        (TxCopy.blankCount i method.toUInt32) q ∧
      q.pc = btcdAMD64CalcSignatureHashBase + 521 ∧ next ptr a b z q

/-- The checked input-slice decision sees both edited arrays
and the original selected index, before the ANYONECANPAY test. -/
def XLegacySequences (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XSequencesThrough tx i input hash signature key method verdict fun _ _ _ _ _ => True

/-- The same caller reaches the input-slicing decision after both
sequence loops or the unchanged path for all other base methods. -/
theorem xLegacySequences (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacySequences tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have edits := xLegacyBlanked bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyBlanked XBlankedThrough XModeThrough at edits
  unfold XLegacySequences XSequencesThrough XBlankedThrough XModeThrough
  apply XScriptsThrough.advance edits
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ entry start copy _ _ _ _ _ _
    ⟨y, run, work, choice, space, u, w, path, test, final, ready, _⟩
  obtain ⟨v, q, walk, stop, done, pc⟩ := final.sequences entry start copy ready
  exact ⟨y, run, work, choice, space, u, w, path, test, final, ready, entry.space, v, q,
    walk, stop, done, pc, trivial⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacySequences_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacySequences tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacySequences (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
