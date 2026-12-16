import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryVerdictRV64

/-!
  # The RV64 public result for ordinary legacy signatures

  Checked claims:
  * All admitted signing and response choices return the Script result at the public nil test.
  * Block weight supplies the transaction bounds required by the execution proof.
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

variable {method : UInt8} {verdict : Bool}

/-- The selected signature decision is published, consumed and returned
at stack depth zero under each independent private stack choice. -/
def RVOrdinaryExecute (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  RVOrdinaryVerdictThrough tx i input hash signature key method verdict fun a y =>
    ∀ scratch, ∃ e f result t,
      ProofSource signature verdict scratch a y e ∧ ProofStep m i sig hash verdict a e f result ∧
      ProofOutcome m verdict result t ∧ (t.regs 10 == 0) = verdict

/-- With two parsed pushes, the matching key and a regular method,
the actual public return agrees with Script for every permitted
service response. -/
theorem rvOrdinaryExecute (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVOrdinaryExecute tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacySigner bounds ordered selected spent unlock locking size same
    passed last regular
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit unlock size input).1
  apply path.reply unlock valid fit size
  intro before a y call code handler scratch
  obtain ⟨e, f, result, source, step⟩ := handler.publish call code ok size scratch
  obtain ⟨t, outcome⟩ := step.finish ok size
  refine ⟨e, f, result, t, source, step, outcome, ?_⟩
  obtain ⟨_, _, _, _, done, _⟩ := outcome
  exact done.2.2.2.2.2.2

/-- A transaction in a weight-bounded block has the same ordinary
legacy verification result on every admitted response. -/
theorem rvOrdinaryExecute_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVOrdinaryExecute tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvOrdinaryExecute (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
