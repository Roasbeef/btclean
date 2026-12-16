import BtcLean.Impl.ISA.X86.EngineWitnessSigningAssertion
import BtcLean.Impl.ISA.Spend.KeyHashLegacyResetX86

/-!
  # The linked writer assertion request on x86-64

  Checked claims:
  * The type hash and first empty cache entry lead to
    the runtime assertion with both descriptors and link intact.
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

/-- The continuation uses the same Reset return and actual checked
type assertion request. It receives no runtime response yet. -/
def XAssertionThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XResetThrough tx i input hash signature key method verdict fun ptr w g x z =>
    ∃ d, WriterRequest z d ∧ next ptr w g x z d

/-- The driver looks up the writer for the digest before the
callback. The request reaches runtime.typeAssert with a linked target,
writer interface and concrete type matching the original hash table. -/
def XLegacyAssertion (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XAssertionThrough tx i input hash signature key method verdict fun _ _ _ _ z d =>
    X86.CheckedTrace (hashAccess permissions) z d ∧ Text.Mapped d.pc btcdAMD64TypeAssert d.mem ∧
    X86.UserSpan (hashAccess permissions).executable d.pc btcdAMD64TypeAssert.size ∧
    readLE d.mem (d.regs 4) 8 = btcdAMD64DoubleHashRawBase + 140 ∧
    readLE d.mem (d.regs 0 + 8) 8 = btcdAMD64WriterTypeBase ∧
    readLE d.mem (btcdAMD64HashITabBase + 8) 8 = d.regs 3

/-- The actual first writer-cache probe misses and reaches the
linked runtime with the concrete digest pointer type. -/
theorem xLegacyAssertion (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyAssertion tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold XLegacyAssertion XAssertionThrough XResetThrough
  have path := xLegacyReset bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyReset XResetThrough at path
  apply XHashStateThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨z, result, state, ptr, _⟩
  obtain ⟨d, request⟩ := result.assertion state
  refine ⟨z, result, state, ptr, d, request, request.trace, ?_⟩
  rw [request.pc, request.caller.1, request.args.1, request.args.2]
  have code := request.methods.typeAssert
  refine ⟨code.1, code.2.1, ?_, request.methods.writer.target, request.methods.writer.concrete⟩
  rw [request.mem, readLE_store64]

/-- This result also follows under block weight and membership. -/
theorem xLegacyAssertion_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyAssertion tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyAssertion (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
