import BtcLean.Impl.ISA.X86.EngineWitnessSigningResetReady
import BtcLean.Impl.ISA.Spend.KeyHashLegacyHashStateX86

/-!
  # The linked SHA-256 Reset on x86-64

  Checked claims:
  * For each accepted callback entry and allocator choice, the
    digest receives the eight independent SHA-256 initial words.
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

/-- A continuation can use the original signing transaction together
with both allocated objects and the checked writer frame. -/
theorem XHashStateThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XHashStateThrough tx i input hash signature key method verdict P)
    (more : ∀ {j s u v t a b z w g x k y : X86.State} {scratch : Memory},
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u →
      SigningCut u v 107 →
      StripReturned (u.regs 0) (keyHashCode hash signature.data) v t →
      CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a →
      CloneRequest tx.body a b →
      CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z →
      SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w →
      SigningWriter tx i hash signature.data method w g x →
      HashRequest x k → HashGrant scratch k y → HashState x y →
      P (u.regs 0) w g x y → Q (u.regs 0) w g x y) :
    XHashStateThrough tx i input hash signature key method verdict Q := by
  unfold XHashStateThrough XWriterThrough XBufferThrough at path ⊢
  apply XInputSliceThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry start copy _ ready
    ⟨before, d, req, replies⟩
  refine ⟨before, d, req, ?_⟩
  intro scratch
  obtain ⟨g, grant, held, after, x, writer, k, ask, results⟩ := replies scratch
  refine ⟨g, grant, held, after, x, writer, k, ask, ?_⟩
  intro privateStack
  obtain ⟨y, fresh, state, pass⟩ := results privateStack
  exact ⟨y, fresh, state, more site cut exit entry start copy ready writer ask fresh state pass⟩

/-- The continuation follows the actual RET to +69, retaining the
saved receiver, origin and all previous service choices. -/
def XResetThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XHashStateThrough tx i input hash signature key method verdict fun ptr w g x y =>
    ∃ z, ResetReturn y z ∧ HashState x z ∧ readLE z.mem (driverSP + 96) 8 = hashPtr ∧
      next ptr w g x z

/-- The resumed driver can read the complete independent initial
state through the pointer in its actual saved slot. -/
def XLegacyReset (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XResetThrough tx i input hash signature key method verdict fun _ _ _ _ z =>
    z.pc = btcdAMD64DoubleHashRawBase + 69 ∧ HashInitial z.mem (readLE z.mem (driverSP + 96) 8)

/-- Every ordinary path reaches the SHA-256 initialized record
through the linked Reset call and its actual return. -/
theorem xLegacyReset (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyReset tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold XLegacyReset XResetThrough
  apply XHashStateThrough.advance (xLegacyHashState bounds ordered selected spent unlock
    locking size same passed last regular)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fresh state _
  obtain ⟨z, result⟩ := fresh.resetReturn state
  obtain ⟨resources, ptr⟩ := result.ready state
  exact ⟨z, result, resources, ptr, result.pc, by rw [ptr]; exact result.initial⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyReset_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyReset tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyReset (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
