import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutpoint
import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputHashRV64

/-!
  # The first full RV64 outpoint in the signing stream

  Checked claims:
  * The input helper regains control with a nil error from the outpoint.
  * The live receiver contains both the previous hash and its index.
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

/-- Continue from the first measured transaction ID under the same
input selection and every admitted private writer stack. -/
theorem RVInputHashThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVInputHashThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d v : State},
      HashWritten x.mem tx i hash signature.data method ptr 0 v →
      P ptr w b x d v → Q ptr w b x d v) :
    RVInputHashThrough tx i input hash signature key method verdict Q := by
  unfold RVInputHashThrough at path ⊢
  apply RVInputWriterThrough.advance path
  intro ptr w b x d u inv children scratch
  obtain ⟨v, run, res, rest⟩ := children scratch
  exact ⟨v, run, res, more res rest⟩

/-- The checked unsigned index write extends the live hash under an
independent choice of private scratch for its SHA response. -/
def RVOutpointThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVInputHashThrough tx i input hash signature key method verdict fun ptr w b x d v =>
    ∀ scratch, ∃ z, InputIndexUpdate x.mem tx i hash signature.data method ptr 0 scratch v z ∧
      ∃ res : HashWritten x.mem tx i hash signature.data method ptr 0 v,
        InputPort x.mem tx i hash signature.data method ptr 0 res.held.outpoint 80 z ∧
        next ptr w b x d z

/-- After the outpoint return, the live digest contains the version,
effective count and the first effective input's complete outpoint. -/
def RVLegacyOutpoint (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVOutpointThrough tx i input hash signature key method verdict fun _ _ _ _ _ z =>
    z.pc = btcdRV64WriteTxInBufBase + 80 ∧ z.regs 10 = 0 ∧ z.regs 11 = 0 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ∃ active : 0 < body.inputs.val.length,
        let prev := (body.inputs.val[0]'active).prevout
        ShaStream.At z.mem hashPtr (SerializerInputs.bytes body 0 ++ prev.txid.val ++
          Codec.encode prev.vout)

/-- The first input's index comes from the same allocated record as
its previous hash, including when only the selected input is signed. -/
theorem rvLegacyOutpoint (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutpoint tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyInputHash bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyInputHash at path
  unfold RVLegacyOutpoint RVOutpointThrough
  apply RVInputHashThrough.advance path
  intro ptr w b x d v res _ scratch
  obtain ⟨z, update, port⟩ := res.transmitIndex scratch
  exact ⟨z, update, res, port, port.pc, port.result.1, port.result.2, size,
    res.held.active, port.ready.stream⟩

/-- A block weight bound suffices for this same full outpoint transmission. -/
theorem rvLegacyOutpoint_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyOutpoint tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyOutpoint (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
