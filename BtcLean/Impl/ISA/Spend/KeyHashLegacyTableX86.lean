import BtcLean.Impl.ISA.X86.EngineWitnessSigningTableState
import BtcLean.Impl.ISA.Spend.KeyHashLegacyAssertionX86

/-!
  # The x86-64 writer method table

  Checked claims:
  * The explicit no-cache-update runtime branch supplies a writer
    table for each private stack. Its method names the loaded code.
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

/-- The runtime's private stack is independent of the earlier
allocations. The original driver is retained for each reply. -/
def XTableThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XAssertionThrough tx i input hash signature key method verdict fun ptr w g x _ d =>
    ∀ scratch, ∃ e, WriterGrant scratch d e ∧ TableState x e ∧ next ptr w g x e

/-- At the resumed caller, the method slot from the actual table in
AX selects the installed Write and the saved digest is initialized. -/
def XLegacyTable (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XTableThrough tx i input hash signature key method verdict fun _ _ _ _ e =>
    e.pc = btcdAMD64DoubleHashRawBase + 140 ∧ HashInitial e.mem (readLE e.mem (driverSP + 96) 8) ∧
    readLE e.mem (e.regs 0) 8 = btcdAMD64WriterTypeBase ∧
    readLE e.mem (e.regs 0 + 8) 8 = btcdAMD64ShaDigestPointerTypeBase ∧
    let methodPC := readLE e.mem (e.regs 0 + 24) 8
    Text.Mapped methodPC btcdAMD64ShaWrite e.mem ∧
    X86.UserSpan (hashAccess permissions).executable methodPC btcdAMD64ShaWrite.size

/-- Each eligible type-assertion response preserves the initial
digest and returns a table containing the linked Write method. -/
theorem xLegacyTable (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTable tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyAssertion bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyAssertion XAssertionThrough XResetThrough at path
  unfold XLegacyTable XTableThrough XAssertionThrough XResetThrough
  apply XHashStateThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨z, result, state, ptr, d, req, _⟩
  refine ⟨z, result, state, ptr, d, req, ?_⟩
  intro scratch
  obtain ⟨e, grant⟩ := req.grant scratch
  have ready := grant.state result state ptr req
  refine ⟨e, grant, ready, grant.pc, ?_⟩
  dsimp only
  rw [ready.args.2, grant.result, grant.fields.2.2.2]
  exact ⟨ready.initial, grant.fields.1, grant.fields.2.1,
    ready.methods.shaWrite.1, ready.methods.shaWrite.2.1⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyTable_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTable tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyTable (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
