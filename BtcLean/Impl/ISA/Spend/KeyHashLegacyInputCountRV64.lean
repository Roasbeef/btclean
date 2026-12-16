import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCountAt
import BtcLean.Impl.ISA.Spend.KeyHashLegacyVersionWrittenRV64

/-!
  # The RV64 CompactSize call for the actual signing inputs

  Checked claims:
  * The effective count reflects ANYONECANPAY and the complete modified vector.
  * The linked input count call follows the nil response without a witness marker.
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

open BtcLean.Serialize

/-- Extend every reached version reply, retaining the actual scratch
grant, body entry and dynamic version call for the next step. -/
theorem RVVersionWrittenThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVVersionWrittenThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d a r t u : State} {second : Memory},
      ScratchGrant second a r → SerializerBody x.mem tx i hash signature.data method ptr r d →
      VersionAt x.mem method tx.body.version d t → VersionWritten x.mem method tx.body.version t u →
      P ptr w b x d u → Q ptr w b x d u) :
    RVVersionWrittenThrough tx i input hash signature key method verdict Q := by
  unfold RVVersionWrittenThrough RVVersionThrough at path ⊢
  apply RVBodyThrough.advance path
  rintro _ _ _ _ _ _ _ _ grant body ⟨t, call, req, reply⟩
  refine ⟨t, call, req, fun scratch => ?_⟩
  obtain ⟨u, done, state, rest⟩ := reply scratch
  exact ⟨u, done, state, more grant body call state rest⟩

/-- The reached count call retains the original body and the four-byte stream. -/
def RVInputCountThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVVersionWrittenThrough tx i input hash signature key method verdict fun ptr w b x d u =>
    ∃ v, InputCountCall (inputCount tx.body method) u v ∧
      WireBody x.mem tx i hash signature.data method ptr v.mem ∧
      WireWriter v.mem (Codec.encode tx.body.version) ∧ next ptr w b x d v

/-- The input count call identifies the effective inputs in the
working transaction and the independent signing transformation. -/
def RVLegacyInputCount (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVInputCountThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdRV64WriteVarIntBufBase ∧ v.regs 1 = btcdRV64TxEncodeBodyBase + 258 ∧
    Text.Mapped v.pc btcdRV64WriteVarIntBuf v.mem ∧
    readLE v.mem (bodySP + 96) 8 = 0 ∧
    v.regs 13 = readLE v.mem (signingSP + 72 + 16) 8 ∧
    0 < inputCount tx.body method ∧ inputCount tx.body method ≤ 2 ^ 15 ∧
    ∃ size : hash.length = 20,
      v.regs 13 = word (LegacySigning.modified tx.body i
        (LegacyInputs.keyHashScript hash signature.data size) method.toUInt32).inputs.val.length

/-- The ordinary signing call skips the witness marker and enters
the measured count method on the selected signing vector. -/
theorem rvLegacyInputCount (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputCount tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyVersionWritten bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyVersionWritten at path
  unfold RVLegacyInputCount RVInputCountThrough
  apply RVVersionWrittenThrough.advance path
  intro ptr w b x d a r t u second grant body call state _
  have data := state.data body call bounds
  obtain ⟨v, send⟩ := state.countCall data
  have ready := send.ready state grant
  have ctx := send.context state body bounds data
  have loaded := (SigningSerial.compact ready.linked).1
  rw [← send.pc] at loaded
  have bound := inputCount_bounds (method := method) data.valid bounds
  refine ⟨v, send, ctx, ready, send.pc, send.link, loaded, ctx.flag,
    send.args.2.trans ctx.data.count.symm, bound.1, bound.2, size, ?_⟩
  rw [send.args.2, inputCount_eq data.valid (LegacyInputs.keyHashScript hash signature.data size)]

/-- Block weight supplies the size bounds for the linked input count call. -/
theorem rvLegacyInputCount_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyInputCount tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyInputCount (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
