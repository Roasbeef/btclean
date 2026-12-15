import BtcLean.Impl.ISA.X86.EngineWitnessSigningMode
import BtcLean.Impl.ISA.Spend.KeyHashLegacyScriptsX86

/-!
  # The checked signing-mode branch

  Checked claims:
  * The measured hash type selects the actual working output count
    before any sequence or output-record write.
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

/-- Continue from the measured mode branch while keeping all earlier
allocator choices and the transaction, script and caller they produced. -/
theorem XScriptsThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XScriptsThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t a b z w x : X86.State},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 107 →
      StripReturned (u.regs 0) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a →
      CloneRequest tx.body a b →
      CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z →
      TxFixture.BodyAt z.mem (RV64.EngineWitness.window 0 + 8) i tx.body →
      SigningCursor tx.body i (u.regs 0) (keyHashCode hash signature.data).length z
        tx.body.inputs.val.length w →
      x.pc = btcdAMD64CalcSignatureHashBase + 443 →
      x.regs = w.regs → x.fsBase = w.fsBase → x.mem = w.mem →
      P (u.regs 0) a b z w x → Q (u.regs 0) a b z w x) :
    XScriptsThrough tx i input hash signature key method verdict Q := by
  unfold XScriptsThrough XCursorThrough at path ⊢
  apply XOutputThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry start _ _ _ _ _
    ⟨z, w, ret, copy, body, run, init, space, j, x, walk, full, out, pc, regs, fs, mem, pass⟩
  exact ⟨z, w, ret, copy, body, run, init, space, j, x, walk, full, out, pc, regs, fs, mem,
    more site cut exit entry start copy body full pc regs fs mem pass⟩

/-- The same caller continues to the start of the appropriate edit loop. -/
def XModeThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XScriptsThrough tx i input hash signature key method verdict fun ptr a b z _ x =>
    ∃ y, X86.CheckedTrace permissions x y ∧
      SigningWork tx.body i method ptr (keyHashCode hash signature.data).length z 0 0 y ∧
      SigningChoice tx.body method y ∧ next ptr a b z y

/-- The active transaction has its final output length and all scripts
edited. No output record or sequence has been changed yet. -/
def XLegacyMode (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XModeThrough tx i input hash signature key method verdict fun _ _ _ _ _ => True

/-- Every ordinary selected caller reaches the measured output count
and the checked start of its remaining edits. -/
theorem xLegacyMode (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyMode tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold XLegacyMode XModeThrough
  apply XScriptsThrough.advance (xLegacyScripts bounds ordered selected spent unlock locking
    size same passed last regular)
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ entry start copy _ full pc regs fs mem _
  obtain ⟨y, path, work, atMode⟩ := full.mode entry start copy regular pc regs fs mem
  exact ⟨y, path, work, atMode, trivial⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyMode_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyMode tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyMode (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
