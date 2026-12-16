import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDriverReturn
import BtcLean.Impl.ISA.Spend.KeyHashLegacySecondRV64

/-!
  # The actual RV64 double-hash return to the signer

  Checked claims:
  * Two measured transfers and the real checked return deliver the independent digest at SP+8.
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

/-- Continue with the reached driver result inside both independent
private stack choices for the two SHA calls. -/
theorem RVSecondThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVSecondThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d u v : State} {scratch : Memory},
      SecondGrant x.mem scratch (Sighash.legacyPreimage (keyHashCode hash signature.data)
        tx.body i method.toUInt32) u v →
      P ptr w b x d v → Q ptr w b x d v) :
    RVSecondThrough tx i input hash signature key method verdict Q := by
  unfold RVSecondThrough at path ⊢
  apply RVSumThrough.advance path
  intro ptr w b x d u _ tail scratch
  obtain ⟨v, grant, held, rest⟩ := tail scratch
  exact ⟨v, grant, held, more grant rest⟩

/-- The digest returned into the signing caller's stack is the
result of the same pair of SHA calls and the same edited transaction. -/
def RVDriverThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVSecondThrough tx i input hash signature key method verdict fun ptr w b x d v =>
    ∃ z, DriverReturned x.mem v z ∧ next ptr w b x d z

/-- The signing caller at +502 regains the 32-byte digest at SP+8,
its original result pointer and the link to the base verifier. -/
def RVLegacyDriver (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVDriverThrough tx i input hash signature key method verdict fun _ _ _ _ _ z =>
    z.pc = btcdRV64CalcSignatureHashBase + 502 ∧
    readLE z.mem (z.regs 2) 8 = btcdRV64BaseSigVerifierVerifyBase + 76 ∧
    readLE z.mem (z.regs 2 + 232) 8 = singlePtr ∧
    ShaReply.argument z.mem (z.regs 2 + 8) 32 =
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).val

/-- The two checked copy loops and real driver epilogue return
the independent signing digest to the caller's SP+8 slot. -/
theorem rvLegacyDriver (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyDriver tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacySecond bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacySecond at path
  unfold RVLegacyDriver RVDriverThrough
  apply RVSecondThrough.advance path
  intro ptr w b x d u v scratch grant _
  obtain ⟨z, ret⟩ := grant.returned
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨z, ret, ret.pc, by rw [ret.caller.1, ret.held.signer],
    by rw [ret.caller.1, ret.held.result], ret.data.trans (grant.digest valid regular)⟩

/-- Block membership and weight supply the same returned signing digest. -/
theorem rvLegacyDriver_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyDriver tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyDriver (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
