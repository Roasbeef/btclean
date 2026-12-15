import BtcLean.Impl.ISA.X86.EngineWitnessSigningProgress
import BtcLean.Impl.ISA.Spend.KeyHashLegacyCursorX86

/-!
  # Editing every input script before selecting a mode

  Checked claims:
  * The original input count terminates the checked loop with
    exactly one live script slice and unchanged sequences and outputs.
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

/-- Both index comparisons and all stores run on the copy returned
by the same four grants. Mode selection sees their exact result. -/
def XScriptsThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XCursorThrough tx i input hash signature key method verdict fun ptr a b z w =>
    ∃ space : TxCopy.Buffers permissions tx.body, ∃ j x,
      X86.CheckedTrace space.outputs.grant w j ∧
      SigningCursor tx.body i ptr (keyHashCode hash signature.data).length z
        tx.body.inputs.val.length j ∧
      X86.CheckedTrace permissions j x ∧ x.pc = btcdAMD64CalcSignatureHashBase + 443 ∧
      x.regs = j.regs ∧ x.fsBase = j.fsBase ∧ x.mem = j.mem ∧ next ptr a b z j x

/-- At the mode test all input scripts reflect the selected index.
Each original sequence and output still has its previous value. -/
def XLegacyScripts (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XScriptsThrough tx i input hash signature key method verdict fun ptr _ _ _ _ x =>
    SigningData tx.body i ptr (keyHashCode hash signature.data).length
      tx.body.inputs.val.length 0 0 x.mem

/-- Exactly one selected input keeps the signing program in the
checked transaction before the mode test. -/
theorem xLegacyScripts (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyScripts tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have cursor := xLegacyCursor bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyCursor XCursorThrough at cursor
  unfold XLegacyScripts XScriptsThrough XCursorThrough
  apply XOutputThrough.advance cursor
  rintro _ _ _ _ _ _ _ _ _ _ _ _ entry start _ _ _ _ _ ⟨z, w, ret, copy, body, run, init, _⟩
  obtain ⟨j, path, full⟩ := init.complete entry start copy
  obtain ⟨x, step, pc, regs, fs, mem⟩ := full.exit entry start copy
  refine ⟨z, w, ret, copy, body, run, init, entry.space, j, x, path, full, step,
    pc, regs, fs, mem, ?_⟩
  simpa only [mem] using full.data

/-- This result also follows under block weight and membership. -/
theorem xLegacyScripts_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyScripts tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyScripts (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
