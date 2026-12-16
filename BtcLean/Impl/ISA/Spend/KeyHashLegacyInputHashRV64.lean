import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireUpdate
import BtcLean.Impl.ISA.Spend.KeyHashLegacyInputWriterRV64

/-!
  # The first previous hash in the RV64 signing stream

  Checked claims:
  * The first effective input supplies exactly 32 bytes of previous hash.
  * The SHA service returns to the outpoint after appending those bytes.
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

/-- Continue the first measured input call on the same selected transaction. -/
theorem RVInputWriterThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVInputWriterThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d u : State},
      InputInvocation x.mem tx i hash signature.data method ptr 0 u →
      P ptr w b x d u → Q ptr w b x d u) :
    RVInputWriterThrough tx i input hash signature key method verdict Q := by
  unfold RVInputWriterThrough at path ⊢
  apply RVCountWrittenThrough.advance path
  rintro _ _ _ _ _ _ _ _ _ _ _ ⟨t, u, start, cursor, run, inv, rest⟩
  exact ⟨t, u, start, cursor, run, inv, more inv rest⟩

/-- The reached outpoint writer contributes the measured transaction ID
under every permitted private SHA stack choice. -/
def RVInputHashThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVInputWriterThrough tx i input hash signature key method verdict fun ptr w b x d u =>
    ∀ scratch, ∃ v, InputHashUpdate x.mem tx i hash signature.data method ptr 0 scratch u v ∧
      HashWritten x.mem tx i hash signature.data method ptr 0 v ∧ next ptr w b x d v

/-- The receiver holds the version, effective count and first previous
hash immediately after the return to the outpoint writer. -/
def RVLegacyInputHash (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVInputHashThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdRV64WriteOutPointBufBase + 92 ∧
    v.regs 10 = 32 ∧ v.regs 11 = 0 ∧ v.regs 12 = 0 ∧
    ∃ size : hash.length = 20,
      let body := LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32
      ∃ active : 0 < body.inputs.val.length,
        ShaStream.At v.mem hashPtr (SerializerInputs.bytes body 0 ++
          (body.inputs.val[0]'active).prevout.txid.val)

/-- The checked calls transmit the first effective input's transaction
ID directly from the row allocated by the earlier copy. -/
theorem rvLegacyInputHash (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputHash tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyInputWriter bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyInputWriter at path
  unfold RVLegacyInputHash RVInputHashThrough
  apply RVInputWriterThrough.advance path
  intro ptr w b x d u inv _ scratch
  obtain ⟨v, update, state⟩ := inv.transmitHash scratch
  exact ⟨v, update, state, state.pc, state.result.1, state.result.2.1, state.result.2.2,
    size, state.held.active, state.state.ready.stream⟩

/-- A block weight limit suffices for the same transaction ID transmission. -/
theorem rvLegacyInputHash_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputHash tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyInputHash (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
