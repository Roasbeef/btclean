import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputHashX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireOutpoint

/-!
  # The first complete x86-64 outpoint

  Checked claims:
  * The checked input and outpoint calls return after both measured SHA writes.
  * The resulting stream agrees with the effective transaction through its first index.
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

/-- The checked hash submission and its exact state remain available
for every independent choice of the following index stack. -/
theorem XInputHashThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XInputHashThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q v : X86.State},
      HashWritten tx i hash signature.data method ptr q 0 v →
      P ptr w g x q v → Q ptr w g x q v) :
    XInputHashThrough tx i input hash signature key method verdict Q := by
  unfold XInputHashThrough at path ⊢
  apply XInputWriterThrough.advance path
  intro ptr w g x q u _ next scratch
  obtain ⟨v, run, done, rest⟩ := next scratch
  exact ⟨v, run, done, more done rest⟩

/-- The second SHA stack is chosen after returning from the first.
The checked index path returns to the caller of the outpoint helper. -/
def XOutpointThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XInputHashThrough tx i input hash signature key method verdict fun ptr w g x q v =>
    ∃ done : HashWritten tx i hash signature.data method ptr q 0 v, ∀ scratch, ∃ z,
      InputIndexUpdate tx i hash signature.data method ptr q 0 scratch v z ∧
      InputPort tx i hash signature.data method ptr q 0 done.held.outpoint 69 z ∧
      next ptr w g x q z

/-- The full first outpoint follows version and count at the input writer's +69. -/
def XLegacyOutpoint (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XOutpointThrough tx i input hash signature key method verdict fun _ _ _ _ _ z =>
    z.pc = btcdAMD64WriteTxInBufBase + 69 ∧ z.regs 0 = 0 ∧ z.regs 3 = 0 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ∃ active : 0 < body.inputs.val.length,
        let prev := (body.inputs.val[0]'active).prevout
        ShaStream.At z.mem hashPtr
          (SerializerInputs.bytes body 0 ++ prev.txid.val ++ Codec.encode prev.vout)

/-- For the selected spend the first measured hash and index
reach the SHA receiver in order and the actual helper returns nil. -/
theorem xLegacyOutpoint (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutpoint tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyInputHash bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyInputHash at path
  unfold XLegacyOutpoint XOutpointThrough
  apply XInputHashThrough.advance path
  intro ptr w g x q v done _
  refine ⟨done, fun scratch => ?_⟩
  obtain ⟨z, update, port⟩ := done.transmitIndex scratch
  exact ⟨z, update, port, port.pc, port.result.1, port.result.2, size,
    done.held.active, port.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyOutpoint_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyOutpoint tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyOutpoint (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
