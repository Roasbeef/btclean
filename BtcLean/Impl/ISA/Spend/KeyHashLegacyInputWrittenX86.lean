import BtcLean.Impl.ISA.Spend.KeyHashLegacyScriptLengthX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireRecord

/-!
  # The first x86-64 input in the signing stream

  Checked claims:
  * Five actual writes supply the independent encoding of one input.
  * The nil result and restored caller reach the encoder at +472.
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

open BtcLean.Serialize

/-- The current input writer supplies all five ordered requests under
the same prior caller, for independent private SHA stacks. -/
def XInputWrittenThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XInputWriterThrough tx i input hash signature key method verdict fun ptr w g x q s =>
    ∀ privateStack, ∃ z, InputWritten tx i hash signature.data method ptr q 0 privateStack s z ∧
      next ptr w g x q z

/-- The first input return leaves the exact first encoded input after
the version and count in SHA, with a nil error at +472. -/
def XLegacyInputWritten (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XInputWrittenThrough tx i input hash signature key method verdict fun _ _ _ _ _ z =>
    z.pc = btcdAMD64TxEncodeBodyBase + 472 ∧ z.regs 0 = 0 ∧ z.regs 3 = 0 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ∃ active : 0 < body.inputs.val.length,
        ShaStream.At z.mem hashPtr (SerializerInputs.bytes body 0 ++
          Codec.encode (body.inputs.val[0]'active))

/-- The reached body call serializes the first effective input through
its five checked writer calls and returns an actual nil pair. -/
theorem xLegacyInputWritten (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputWritten tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyInputWriter bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyInputWriter at path
  unfold XLegacyInputWritten XInputWrittenThrough
  apply XInputWriterThrough.advance path
  intro ptr w g x q s inv _ privateStack
  obtain ⟨z, done⟩ := inv.write privateStack
  refine ⟨z, done, done.returned.pc, done.returned.result.1, done.returned.result.2,
    size, inv.held.active, ?_⟩
  have stream := done.returned.ready.stream
  rw [SerializerInputs.step done.returned.held.active] at stream
  exact stream

/-- This result also follows under block weight and membership. -/
theorem xLegacyInputWritten_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputWritten tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyInputWritten (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
