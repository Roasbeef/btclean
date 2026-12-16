import BtcLean.Impl.ISA.Spend.KeyHashLegacyPlacedRV64
import BtcLean.Impl.ISA.RV64.EngineWitnessProofOutcome

/-!
  # Public RV64 Execute agreement for the missing-output SINGLE branch

  Checked claims:
  * Under the two successful parses, matching key commitment and zero
    flags, the returned nil test agrees with the independent Script rule.
  * The selected input, same scoped primitive replies and real return
    instruction are used on both the accepting and rejecting branches.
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

/-- Continue each independently chosen private stack to the corresponding
final result, with the same published item and original selected input. -/
theorem RVPlacedThrough.advance {P Q : State → Prop}
    (path : RVPlacedThrough tx i input hash signature key expected verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {a e f result}, ProofStep
      (verifierMemory tx.body i input input.scriptSig.code.val hash)
      i input.scriptSig.code.val hash verdict a e f result → P result → Q result) :
    RVPlacedThrough tx i input hash signature key expected verdict Q := by
  apply RVVerdictThrough.advance path unlock
  rintro _ _ _ _ _ _ ⟨before, a, call, entered, grant⟩
  refine ⟨before, a, call, entered, fun scratch => ?_⟩
  obtain ⟨e, f, result, branch, step, old⟩ := grant scratch
  exact ⟨e, f, result, branch, step, more step old⟩

/-- The signature result returned by the actual stack machine at depth
zero agrees with the independently evaluated spending rule. -/
def RVLegacyExecute (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  let m := verifierMemory tx.body i input input.scriptSig.code.val hash
  RVPlacedThrough tx i input hash signature key method verdict fun result =>
    ∃ t, ProofOutcome m verdict result t ∧ (t.regs 10 == 0) = verdict

variable {method : UInt8}

/-- With a missing SINGLE output, both successful parses and matching
key commitment, the checked Execute nil test agrees with Script after
every admitted earlier scratch choice. -/
theorem rvLegacyExecute (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    RVLegacyExecute tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyPlaced bounds ordered selected spent unlock locking size same passed
    last single missing
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit unlock size input).1
  apply RVPlacedThrough.advance path unlock
  intro _ _ _ _ step _
  obtain ⟨t, outcome⟩ := step.finish ok size
  refine ⟨t, outcome, ?_⟩
  obtain ⟨_, _, _, _, returned, _⟩ := outcome
  exact returned.2.2.2.2.2.2

/-- Membership in a weight-bounded block gives the same public return. -/
theorem rvLegacyExecute_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    RVLegacyExecute tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyExecute (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last single missing

end BtcLean.Impl.ISA.Spend.KeyHashFixture
