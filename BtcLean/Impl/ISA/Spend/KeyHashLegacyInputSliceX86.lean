import BtcLean.Impl.ISA.X86.EngineWitnessSigningSlice
import BtcLean.Impl.ISA.Spend.KeyHashLegacySequencesX86

/-!
  # The legacy input slice after the bit test

  Checked claims:
  * The checked input header selects all inputs or exactly one.
    Both modes retain the edited records and the correct output count.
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

/-- Continue from the completed editing passes while keeping all earlier
allocator choices and the transaction, script and caller they produced. -/
theorem XSequencesThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XSequencesThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t a b z q : X86.State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 107 →
      StripReturned (u.regs 0) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a →
      CloneRequest tx.body a b →
      CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z →
      TxFixture.BodyAt z.mem (RV64.EngineWitness.window 0 + 8) i tx.body →
      SigningWork tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z
        (TxCopy.sequenceCount method.toUInt32 tx.body.inputs.val.length)
        (TxCopy.blankCount i method.toUInt32) q →
      q.pc = btcdAMD64CalcSignatureHashBase + 521 →
      P (u.regs 0) a b z q → Q (u.regs 0) a b z q) :
    XSequencesThrough tx i input hash signature key method verdict Q := by
  unfold XSequencesThrough XBlankedThrough XModeThrough at path ⊢
  apply XScriptsThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ site cut exit entry start copy body _ _ _ _ _
    ⟨y, run, work, choice, space, u, w, track, test, final, ready, ar, v, q, walk, stop,
      done, pc, pass⟩
  exact ⟨y, run, work, choice, space, u, w, track, test, final, ready, ar, v, q, walk,
    stop, done, pc, more site cut exit entry start copy body done pc pass⟩

/-- The checked update runs on the same edited arrays under every
earlier scratch choice, retaining the original script and method. -/
def XInputSliceThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XSequencesThrough tx i input hash signature key method verdict fun ptr a b z q =>
    ∃ x, X86.CheckedTrace permissions q x ∧
      SigningReady tx.body i method ptr (keyHashCode hash signature.data).length z x ∧
      next ptr a b z x

/-- The same reached transaction supplies the measured input and
output headers immediately before the digest buffer request. -/
def XLegacyInputSlice (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XInputSliceThrough tx i input hash signature key method verdict fun _ _ _ _ x =>
    TxCopy.SigningSlice x.mem (signingSP + 72 + 8) i tx.body.inputs.val.length method.toUInt32 ∧
    TxCopy.OutputSlice x.mem (signingSP + 72 + 32) i tx.body.outputs.val.length method.toUInt32

/-- The original method selects the signing inputs. The checked
path retains all outputs required by the same method. -/
theorem xLegacyInputSlice (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputSlice tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold XLegacyInputSlice XInputSliceThrough
  apply XSequencesThrough.advance (xLegacySequences bounds ordered selected spent unlock
    locking size same passed last regular)
  intro _ _ _ _ _ _ _ _ _ _ _ _ entry start copy _ work pc _
  obtain ⟨x, step, ready⟩ := work.ready entry start copy pc
  exact ⟨x, step, ready, ready.fields.inputSlice, ready.fields.outputSlice regular⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyInputSlice_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputSlice tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyInputSlice (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
