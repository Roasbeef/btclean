import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSecondBytes
import BtcLean.Impl.ISA.Spend.KeyHashLegacySumRV64

/-!
  # The returned RV64 legacy signing digest on the driver stack

  Checked claims:
  * The same first digest is consumed by the one-shot SHA service.
  * Every caller stack result agrees with the independent selected legacy digest.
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

/-- Continue at the measured second SHA invocation after every
allowed Sum reply, retaining its actual first digest argument. -/
theorem RVSumThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVSumThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d u : State},
      SecondCall x.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
        tx.body i method.toUInt32) u →
      P ptr w b x d u → Q ptr w b x d u) :
    RVSumThrough tx i input hash signature key method verdict Q := by
  unfold RVSumThrough at path ⊢
  apply RVMessageThrough.advance path
  intro ptr w b x d v _ data
  obtain ⟨s, first, req, mem, tail⟩ := data
  refine ⟨s, first, req, mem, ?_⟩
  intro scratch
  obtain ⟨t, u, grant, steps, state, same, rest⟩ := tail scratch
  exact ⟨t, u, grant, steps, state, same, more state rest⟩

/-- The result at SP+8 and the two caller links survive each allowed
choice of lower scratch for the one-shot SHA service. -/
def RVSecondThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVSumThrough tx i input hash signature key method verdict fun ptr w b x d u =>
    ∀ scratch, ∃ v, SecondGrant x.mem scratch
      (Sighash.legacyPreimage (keyHashCode hash signature.data)
        tx.body i method.toUInt32) u v ∧ DriverHeld x.mem v.mem ∧ next ptr w b x d v

/-- The actual 32-byte result on the driver's stack is the selected
signing digest before the driver's copy loops start. -/
def RVLegacySecond (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVSecondThrough tx i input hash signature key method verdict fun _ _ _ _ _ v =>
    v.pc = btcdRV64DoubleHashRawBase + 192 ∧
    readLE v.mem (v.regs 2) 8 = btcdRV64CalcSignatureHashBase + 502 ∧
    ShaReply.argument v.mem (v.regs 2 + 8) 32 =
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).val

/-- Under the scoped one-shot SHA effect, the actual first digest
gives the independent selected signing digest at SP+8. -/
theorem rvLegacySecond (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacySecond tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacySum bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacySum at path
  unfold RVLegacySecond RVSecondThrough
  apply RVSumThrough.advance path
  intro ptr w b x d u call _ scratch
  obtain ⟨v, grant⟩ := call.grant scratch
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨v, grant, grant.held, grant.pc, by rw [grant.caller.1, grant.held.driver],
    grant.digest valid regular⟩

/-- Block membership and weight supply the same stack digest. -/
theorem rvLegacySecond_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacySecond tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacySecond (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
