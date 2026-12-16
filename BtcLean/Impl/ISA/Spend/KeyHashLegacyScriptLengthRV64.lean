import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWirePrefixExit
import BtcLean.Impl.ISA.Spend.KeyHashLegacyOutpointRV64

/-!
  # The measured RV64 script count in the signing stream

  Checked claims:
  * The effective script replaces the original unlocking program at this index.
  * Its own live length supplies the next CompactSize in the stream.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer

variable {method : UInt8} {verdict : Bool}

open BtcLean.Serialize BtcLean.Impl.ISA.RV64

/-- Continue from the first checked outpoint under every permitted
choice of the index writer's private scratch. -/
theorem RVOutpointThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVOutpointThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d v z : State}
      (res : HashWritten x.mem tx i hash signature.data method ptr 0 v),
      InputPort x.mem tx i hash signature.data method ptr 0 res.held.outpoint 80 z →
      P ptr w b x d z → Q ptr w b x d z) :
    RVOutpointThrough tx i input hash signature key method verdict Q := by
  unfold RVOutpointThrough at path ⊢
  apply RVInputHashThrough.advance path
  intro ptr w b x d v _ children scratch
  obtain ⟨z, run, res, port, rest⟩ := children scratch
  exact ⟨z, run, res, port, more res port rest⟩

/-- The reached input helper passes the effective script to the
counted-byte helper. Its measured length reaches the SHA stream. -/
def RVScriptLengthThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVOutpointThrough tx i input hash signature key method verdict fun ptr w b x d z =>
    ∃ held : InputHeld x.mem tx i hash signature.data method ptr 0 z.mem,
      ∀ scratch, ∃ t, InputLengthUpdate x.mem tx i hash signature.data method ptr 0
        held.outpoint scratch z t ∧
        CountedScript x.mem tx i hash signature.data method ptr 0 held.outpoint t ∧
        next ptr w b x d t

/-- The encoder reaches the actual payload test with both error
words clear and the measured script length already in the receiver. -/
def RVLegacyScriptLength (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVScriptLengthThrough tx i input hash signature key method verdict fun _ _ _ _ _ t =>
    t.pc = btcdRV64WriteVarBytesBufBase + 86 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ∃ active : 0 < body.inputs.val.length,
        let x := body.inputs.val[0]'active
        ShaStream.At t.mem hashPtr (SerializerInputs.bytes body 0 ++ x.prevout.txid.val ++
          Codec.encode x.prevout.vout ++
          CompactSize.encode (UInt64.ofNat x.scriptSig.code.val.length))

/-- The actual script count, including a zero count for an omitted
input, follows the checked previous hash and index. -/
theorem rvLegacyScriptLength (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyScriptLength tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyOutpoint bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyOutpoint at path
  unfold RVLegacyScriptLength RVScriptLengthThrough
  apply RVOutpointThrough.advance path
  intro ptr w b x d v z res port _
  refine ⟨port.held, ?_⟩
  intro scratch
  obtain ⟨t, update, counted⟩ := port.transmitLength port.held.prefixRoom scratch
  exact ⟨t, update, counted, counted.returned.1, counted.returned.2.1, counted.returned.2.2,
    size, counted.held.active, counted.live.ready.stream⟩

/-- A block weight bound suffices for the same script count transmission. -/
theorem rvLegacyScriptLength_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyScriptLength tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyScriptLength (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
