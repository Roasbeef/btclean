import BtcLean.Impl.ISA.Spend.KeyHashLegacyVerdictRV64
import BtcLean.Impl.ISA.RV64.EngineWitnessProofPublished

/-!
  # The RV64 missing-output SINGLE verdict reaches the last depth check

  Checked claims:
  * A verified signature reaches the real one-byte allocation and a failed
    verification selects the empty slice with no new object.
  * The actual CHECKSIG outcome reaches the same final locking-script cursor.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine

variable {expected : UInt8} {verdict : Bool}

/-- Every previous service choice is followed through the returned
bit, the corresponding stack publication and both handler epilogues. -/
def RVPlacedThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) (next : State → Prop) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  RVVerdictThrough tx i input hash signature key method verdict fun y =>
    ∃ before a, CheckSigCall m i sig hash signature key before a ∧
      ProofHandler a y signature verdict ∧ ∀ scratch, ∃ e f result,
        ProofSource signature verdict scratch a y e ∧
        ProofStep m i sig hash verdict a e f result ∧ next result

/-- CHECKSIG has returned the actual item to the final Step test. -/
def RVLegacyPlaced (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVPlacedThrough tx i input hash signature key method verdict fun _ => True

variable {method : UInt8}

/-- The measured bit controls the checked publication and survives
the handler returns as the sole stack item. -/
theorem rvLegacyPlaced (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    RVLegacyPlaced tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyVerdict bounds ordered selected spent unlock locking size same passed
    last single missing
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit unlock size input).1
  apply RVVerdictThrough.advance path unlock
  intro before a y call code entered _
  refine ⟨before, a, call, entered, fun scratch => ?_⟩
  obtain ⟨e, f, result, side, step⟩ := entered.publish call code ok size scratch
  exact ⟨e, f, result, side, step, trivial⟩

/-- The same stack and cursor follow from the block weight bound. -/
theorem rvLegacyPlaced_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    RVLegacyPlaced tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyPlaced (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last single missing

end BtcLean.Impl.ISA.Spend.KeyHashFixture
