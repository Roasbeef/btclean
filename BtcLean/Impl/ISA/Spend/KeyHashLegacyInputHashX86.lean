import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputWriterX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireUpdate

/-!
  # The first x86-64 input hash in the writer stream

  Checked claims:
  * The transaction writer follows both nested calls and the reached SHA response.
  * The effective record supplies the 32 bytes after version and input count.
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

/-- Keep the checked first input call and all preceding replies when
continuing through the nested outpoint helper. -/
theorem XInputWriterThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XInputWriterThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q u : X86.State},
      InputInvocation tx i hash signature.data method ptr q 0 u →
      P ptr w g x q u → Q ptr w g x q u) :
    XInputWriterThrough tx i input hash signature key method verdict Q := by
  unfold XInputWriterThrough at path ⊢
  apply XCountWrittenThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨s, u, start, cur, go, inv, rest⟩
  exact ⟨s, u, start, cur, go, inv, more inv rest⟩

/-- Under every private SHA scratch choice the transaction ID is
appended to the prior stream of version and effective input count. -/
def XInputHashThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XInputWriterThrough tx i input hash signature key method verdict fun ptr w g x q u =>
    ∀ scratch, ∃ v, InputHashUpdate tx i hash signature.data method ptr q 0 scratch u v ∧
      HashWritten tx i hash signature.data method ptr q 0 v ∧ next ptr w g x q v

/-- The writer returns with the entire first transaction ID and a nil error. -/
def XLegacyInputHash (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XInputHashThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdAMD64WriteOutPointBufBase + 66 ∧ v.regs 0 = 32 ∧ v.regs 3 = 0 ∧ v.regs 1 = 0 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ∃ active : 0 < body.inputs.val.length,
        ShaStream.At v.mem hashPtr (SerializerInputs.bytes body 0 ++
          (body.inputs.val[0]'active).prevout.txid.val)

/-- The actual outpoint writer sends the first effective input's
previous transaction ID through the measured SHA method. -/
theorem xLegacyInputHash (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputHash tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyInputWriter bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyInputWriter at path
  unfold XLegacyInputHash XInputHashThrough
  apply XInputWriterThrough.advance path
  intro ptr w g x q u inv _ scratch
  obtain ⟨v, run, done⟩ := inv.transmitHash scratch
  exact ⟨v, run, done, done.pc, done.result.1, done.result.2.1, done.result.2.2,
    size, done.held.active, done.state.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyInputHash_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyInputHash tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyInputHash (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
