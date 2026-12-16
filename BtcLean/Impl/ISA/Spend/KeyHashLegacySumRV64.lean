import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSecondCall
import BtcLean.Impl.ISA.Spend.KeyHashLegacyMessageRV64

/-!
  # The measured first RV64 digest at the second SHA call

  Checked claims:
  * Every private stack choice returns the actual finalized digest from the measured receiver.
  * The second linked SHA call receives those same bytes and an actual continuation.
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

/-- The complete stream and both checked returns remain available
inside each choice of the last SHA writer stack. -/
theorem RVMessageThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVMessageThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d v : State},
      MessageReady x.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
        tx.body i method.toUInt32) v →
      P ptr w b x d v → Q ptr w b x d v) :
    RVMessageThrough tx i input hash signature key method verdict Q := by
  unfold RVMessageThrough at path ⊢
  apply RVTagWriterThrough.advance path
  intro ptr w b x d t hx body _ data
  obtain ⟨size, req, tail⟩ := data
  refine ⟨size, req, ?_⟩
  intro scratch
  obtain ⟨u, v, grant, steps, state, rest⟩ := tail scratch
  exact ⟨u, v, grant, steps, state, more state rest⟩

/-- An empty-prefix Sum and the subsequent SHA invocation use their
own links and preserve the signing caller under every scratch choice. -/
def RVSumThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVMessageThrough tx i input hash signature key method verdict fun ptr w b x d v =>
    let prior := Sighash.legacyPreimage (keyHashCode hash signature.data)
      tx.body i method.toUInt32
    ∃ s, CheckedTrace permissions v s ∧ WireSumRequest x.mem prior s ∧ s.mem = v.mem ∧
      ∀ scratch, ∃ t u, WireSumGrant x.mem scratch prior s t ∧
        CheckedTrace permissions t u ∧ SecondCall x.mem prior u ∧ u.mem = t.mem ∧
        next ptr w b x d u

/-- The one-shot SHA call receives the measured digest in a 32-byte
slice. Hashing these bytes gives the independent legacy digest. -/
def RVLegacySum (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVSumThrough tx i input hash signature key method verdict fun _ _ _ _ _ u =>
    u.pc = btcdRV64Sha256Base ∧ u.regs 1 = btcdRV64DoubleHashRawBase + 192 ∧
    u.regs 10 = sumPtr ∧ u.regs 11 = 32 ∧ u.regs 12 = 32 ∧
    let code := keyHashCode hash signature.data
    let bytes := ShaReply.argument u.mem (u.regs 10) (u.regs 11)
    bytes = Sha256.sha256 (Sighash.legacyPreimage code tx.body i method.toUInt32) ∧
      Sha256.sha256 bytes = (Sighash.legacy code tx i method.toUInt32).val

/-- The two driver calls, separated by the explicit Sum service, pass
the complete first digest of the actual selected signing preimage. -/
theorem rvLegacySum (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacySum tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyMessage bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyMessage at path
  unfold RVLegacySum RVSumThrough
  apply RVMessageThrough.advance path
  intro ptr w b x d v ready _
  obtain ⟨s, steps, req, mem⟩ := ready.sum
  refine ⟨s, steps, req, mem, ?_⟩
  intro scratch
  obtain ⟨t, grant⟩ := req.grant scratch
  obtain ⟨u, run, call, same⟩ := grant.send
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨t, u, grant, run, call, same, call.pc, call.link, call.slice.1,
    call.slice.2.1, call.slice.2.2, call.argument, call.digest valid regular⟩

/-- Block membership and weight imply the same first digest transfer. -/
theorem rvLegacySum_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacySum tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacySum (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
