import BtcLean.Impl.ISA.X86.EngineWitnessSigningCallback
import BtcLean.Impl.ISA.Spend.KeyHashLegacyTableX86

/-!
  # The x86-64 legacy signing callback

  Checked claims:
  * The driver calls the linked closure with the captured signing
    message and an initialized writer referencing the installed Write.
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

/-- The driver reaches the callback on every earlier service path. -/
def XCallbackThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XTableThrough tx i input hash signature key method verdict fun ptr w g x e =>
    ∃ c, SigningCallback tx i hash signature.data method x e c ∧ next ptr w g x c

/-- The reached callback and writer method are both executable. Its
DX capture identifies the signing message and BX the initial digest. -/
def XLegacyCallback (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XCallbackThrough tx i input hash signature key method verdict fun _ _ _ _ c =>
    SigningMessage tx i hash signature.data method c.mem (c.regs 2) ∧
    HashInitial c.mem (c.regs 3) ∧ c.pc = btcdAMD64CalcSignatureHashFuncBase ∧
    Text.Mapped c.pc btcdAMD64CalcSignatureHashFunc c.mem ∧
    X86.UserSpan (hashAccess permissions).executable c.pc btcdAMD64CalcSignatureHashFunc.size ∧
    let methodPC := readLE c.mem (c.regs 0 + 24) 8
    Text.Mapped methodPC btcdAMD64ShaWrite c.mem ∧
    X86.UserSpan (hashAccess permissions).executable methodPC btcdAMD64ShaWrite.size

/-- The ordinary signing driver calls the actual closure with the
measured transaction, method and linked SHA-256 writer. -/
theorem xLegacyCallback (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyCallback tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyTable bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyTable XTableThrough XAssertionThrough XResetThrough at path
  unfold XLegacyCallback XCallbackThrough XTableThrough XAssertionThrough XResetThrough
  apply XHashStateThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ site cut exit entry start copy ready writer _ _ _
    ⟨z, result, state, ptr, d, req, replies⟩
  refine ⟨z, result, state, ptr, d, req, ?_⟩
  intro temp
  obtain ⟨e, grant, live, _⟩ := replies temp
  obtain ⟨c, atCall⟩ := grant.invoke live writer site cut exit entry start copy ready
    selected unlock size regular
  refine ⟨e, grant, live, c, atCall, atCall.message, atCall.initial, atCall.call.pc, ?_⟩
  dsimp only
  rw [atCall.call.pc, atCall.table.2.2.2]
  have code := SigningSerial.callback atCall.linked
  exact ⟨code.1, code.2.1.mono (fun _ seen => ⟨seen.1, Or.inl seen.2⟩),
    atCall.methods.shaWrite.1, atCall.methods.shaWrite.2.1⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyCallback_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyCallback tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyCallback (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
