import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutpointX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWirePrefix

/-!
  # The length of the first x86-64 signing script

  Checked claims:
  * The caller transmits the actual script length after the complete outpoint.
  * The encoded length precedes the script payload in the same SHA stream.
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

/-- Continue at the measured outpoint return, retaining the earlier
writer choices and the effective row at that state. -/
theorem XOutpointThrough.advance {verdict : Bool}
    {P Q : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop}
    (path : XOutpointThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q z : X86.State}
      (held : InputHeld tx i hash signature.data method ptr q 0 z.mem),
      InputPort tx i hash signature.data method ptr q 0 held.outpoint 69 z →
      P ptr w g x q z → Q ptr w g x q z) :
    XOutpointThrough tx i input hash signature key method verdict Q := by
  unfold XOutpointThrough at path ⊢
  apply XInputHashThrough.advance path
  rintro _ _ _ _ _ _ _ ⟨done, next⟩
  refine ⟨done, fun scratch => ?_⟩
  obtain ⟨z, run, port, rest⟩ := next scratch
  exact ⟨z, run, port, more port.held port rest⟩

/-- The first script count follows the reached outpoint in the same
input frame. Its SHA write admits every private stack choice. -/
def XScriptLengthThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  XOutpointThrough tx i input hash signature key method verdict fun ptr w g x q z =>
    ∃ held : InputHeld tx i hash signature.data method ptr q 0 z.mem, ∀ scratch, ∃ v,
      InputLengthUpdate tx i hash signature.data method ptr q 0 held.outpoint scratch z v ∧
      CountedScript tx i hash signature.data method ptr q 0 held.outpoint v ∧
      next ptr w g x q v

/-- The stream at the checked count return contains the previous outpoint
and the independently encoded length of the same effective script. -/
def XLegacyScriptLength (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XScriptLengthThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdAMD64WriteVarBytesBufBase + 61 ∧ v.regs 0 = 0 ∧ v.regs 3 = 0 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ∃ active : 0 < body.inputs.val.length,
        let x := body.inputs.val[0]'active
        ShaStream.At v.mem hashPtr (SerializerInputs.bytes body 0 ++ x.prevout.txid.val ++
          Codec.encode x.prevout.vout ++
          CompactSize.encode (UInt64.ofNat x.scriptSig.code.val.length))

/-- The initial signing script length is sent through the checked
variable and CompactSize helpers with their original caller and buffer. -/
theorem xLegacyScriptLength (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyScriptLength tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyOutpoint bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyOutpoint at path
  unfold XLegacyScriptLength XScriptLengthThrough
  apply XOutpointThrough.advance path
  intro ptr w g x q z held port _
  refine ⟨held, fun scratch => ?_⟩
  obtain ⟨v, update, counted⟩ := port.transmitLength held.prefixRoom scratch
  exact ⟨v, update, counted, counted.state.pc, counted.state.result.1, counted.state.result.2,
    size, held.active, counted.state.ready.stream⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyScriptLength_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyScriptLength tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyScriptLength (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
