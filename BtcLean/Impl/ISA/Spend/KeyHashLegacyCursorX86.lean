import BtcLean.Impl.ISA.X86.EngineWitnessSigningCursor
import BtcLean.Impl.ISA.Spend.KeyHashLegacyCopiedX86

/-!
  # The signing cursor on the selected transaction

  Checked claims:
  * The linked return and working copy reach the zero test with all
    script registers and records drawn from the same transaction.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old window)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8}

/-- The same four allocator replies and completed return lead
directly to the first input script test. -/
def XCursorThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XOutputThrough tx i input hash signature key method verdict fun ptr a b y =>
    ∃ z w, CloneReturn tx.body y z ∧
      CloneCopied tx.body i method ptr (keyHashCode hash signature.data) a b z ∧
      TxFixture.BodyAt z.mem (window 0 + 8) i tx.body ∧
      X86.CheckedTrace permissions z w ∧
      SigningCursor tx.body i ptr (keyHashCode hash signature.data).length z 0 w ∧
      next ptr a b z w

/-- Before the first edit, both copied arrays have their original
ordered fields and the cursor starts at zero. -/
def XLegacyCursor (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XCursorThrough tx i input hash signature key method verdict fun _ _ _ _ _ => True

/-- Every ordinary signing path reaches the script test with both
arrays and the original script words from the reached caller. -/
theorem xLegacyCursor (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyCursor tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold XLegacyCursor XCursorThrough
  apply XOutputThrough.advance (xLegacyCopied bounds ordered selected spent unlock locking
    size same passed last regular)
  rintro _ _ _ _ _ _ _ _ _ _ _ _ entry start _ _ _ _ _ ⟨z, ret, copy, body, _⟩
  obtain ⟨w, run, init⟩ := ret.cursor entry start copy
  exact ⟨z, w, ret, copy, body, run, init, trivial⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyCursor_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyCursor tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyCursor (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
