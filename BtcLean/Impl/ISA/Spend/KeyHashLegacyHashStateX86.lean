import BtcLean.Impl.ISA.X86.EngineWitnessSigningHashState
import BtcLean.Impl.ISA.Spend.KeyHashLegacyWriterX86

/-!
  # The x86-64 hash driver's fresh digest record

  Checked claims:
  * The reached allocator receives the loaded digest type and
    returns to +54 with a fresh 120-byte record. The hash table
    names the actual executable Reset method.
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

/-- Every earlier allocation choice fixes its own callback invocation.
The digest allocator then has an independent private stack. -/
def XHashStateThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XWriterThrough tx i input hash signature key method verdict fun ptr w g x =>
    ∃ k, HashRequest x k ∧ ∀ scratch, ∃ y,
      HashGrant scratch k y ∧ HashState x y ∧ next ptr w g x y

/-- The resumed driver receives a zeroed digest object. The actual
linked hash interface names the executable Reset method. -/
def XLegacyHashState (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XHashStateThrough tx i input hash signature key method verdict fun _ _ _ _ y =>
    y.pc = btcdAMD64DoubleHashRawBase + 54 ∧
    (∀ j : Nat, j < 120 → y.mem (y.regs 0 + word j) = 0) ∧
    let reset := readLE y.mem (btcdAMD64HashITabBase + 32) 8
    Text.Mapped reset btcdAMD64ShaReset y.mem ∧
    X86.UserSpan (hashAccess permissions).executable reset btcdAMD64ShaReset.size

/-- The ordinary path reaches the digest allocation and resumes
with a zeroed object. Reset has yet to execute. -/
theorem xLegacyHashState (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyHashState tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyWriter bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyWriter XWriterThrough XBufferThrough at path
  unfold XLegacyHashState XHashStateThrough XWriterThrough XBufferThrough
  apply XInputSliceThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ site cut exit entry start copy _ ready
    ⟨before, k, req, replies⟩
  refine ⟨before, k, req, ?_⟩
  intro scratch
  obtain ⟨g, grant, held, after, x, writer, _⟩ := replies scratch
  obtain ⟨d, ask⟩ := writer.ask site cut exit entry start copy ready unlock size
  refine ⟨g, grant, held, after, x, writer, d, ask, ?_⟩
  intro privateStack
  obtain ⟨y, fresh⟩ := ask.grant privateStack
  have state := fresh.state writer ask
  refine ⟨y, fresh, state, fresh.pc, ?_, ?_⟩
  · rw [fresh.result]
    exact fresh.zero
  dsimp only
  rw [state.methods.writer.reset]
  exact ⟨state.methods.shaReset.1, state.methods.shaReset.2.1⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyHashState_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyHashState tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyHashState (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
