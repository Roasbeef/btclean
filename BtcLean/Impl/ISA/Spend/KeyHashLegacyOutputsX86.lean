import BtcLean.Impl.ISA.X86.EngineWitnessCloneOutputProgress
import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputRowsX86

/-!
  # The completed transaction arrays on x86-64

  Checked claims:
  * The checked output loop reaches the epilogue with the full input
    and output fields copied from the same transaction.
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

/-- A continuation sees the completed input path and the same
fourth allocator response under all preceding scratch choices. -/
theorem XInputThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → Prop}
    (path : XInputThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr t a b w u v fourth}
      (entry : CloneAt tx.body i method ptr (keyHashCode hash signature.data) t a),
      CloneRequest tx.body a b → CloneInput tx.body i a b tx.body.inputs.val.length w →
      CloneOutputs tx.body entry.space fourth w u v → P ptr a b v → Q ptr a b v) :
    XInputThrough tx i input hash signature key method verdict Q := by
  unfold XInputThrough at path ⊢
  apply XCloneThrough.advance path
  rintro ptr t a b entry start ⟨types, space, before⟩
  refine ⟨types, space, ?_⟩
  intro first second third fourth
  obtain ⟨c, d, e, f, g, z, w, u, v, launch, cursor, init, run, full, out,
    frame, fields, copied, pass⟩ := before first second third fourth
  exact ⟨c, d, e, f, g, z, w, u, v, launch, cursor, init, run, full, out,
    frame, fields, copied, more entry start full out pass⟩

/-- The input path continues with the original output count and
tables, then reaches the branch to the final copy of the header. -/
def XOutputThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → Prop) : Prop :=
  XInputThrough tx i input hash signature key method verdict fun ptr a b v =>
    ∃ space : TxCopy.Buffers permissions tx.body, ∃ q j y, X86.CheckedTrace permissions v q ∧
      CloneOutput tx.body i a b 0 q ∧ X86.CheckedTrace space.outputs.grant q j ∧
      CloneOutput tx.body i a b tx.body.outputs.val.length j ∧
      X86.CheckedTrace permissions j y ∧ y.pc = btcdAMD64ShallowCopyTxBase + 807 ∧
      y.regs = j.regs ∧ y.fsBase = j.fsBase ∧ y.mem = j.mem ∧ next ptr a b y

/-- All inputs and every populated output slot retain the original
ordered records at the checked branch to the helper epilogue. -/
def XLegacyOutputs (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XOutputThrough tx i input hash signature key method verdict fun ptr _ _ y =>
    TxCopy.InputPass y.mem tx.body i ptr (keyHashCode hash signature.data).length 0 0 ∧
    ∀ j (lt : j < tx.body.outputs.val.length),
      readLE y.mem (TxCopy.outputTable + word (8 * j)) 8 = TxCopy.outputRows + word (32 * j) ∧
      TxRecord.OutputAt y.mem (TxCopy.outputRows + word (32 * j))
        (TxFixture.outputScript tx.body j) tx.body.outputs.val[j]

/-- The output loop publishes each complete row and preserves the
copied inputs under the four ordered allocation replies. -/
theorem xLegacyOutputs (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputs tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold XLegacyOutputs XOutputThrough
  apply XInputThrough.advance (xLegacyInputRows bounds ordered selected spent unlock locking
    size same passed last regular)
  intro ptr t a b w u v fourth entry start prior outputs _
  obtain ⟨q, setup, first⟩ := outputs.start entry start prior
  obtain ⟨j, run, full⟩ := first.complete entry start
  obtain ⟨y, step, test, regs, fs, mem⟩ := full.exit entry start
  refine ⟨entry.space, q, j, y, setup, first, run, full, step, test, regs, fs, mem, ?_⟩
  dsimp only
  rw [mem]
  exact ⟨full.inputs.beginInputs entry.tx _ _, fun _ lt => full.done.output entry.tx lt lt⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyOutputs_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutputs tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyOutputs (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
