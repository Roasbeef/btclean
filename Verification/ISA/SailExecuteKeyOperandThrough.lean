import SailExecuteKeyOperandView

/-!
  # The paired constructor arguments for any matched input

  Keep the paired pop path available to continuations under every
  earlier response. Each permitted scratch assignment reaches a
  concrete verifier entry.

  Checked claims:
  * The selected input and key supply the actual constructor arguments.
  * The paired transfer also satisfies the existing checked client.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory VerifierContext)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {P Q : State → State → Prop}

/-- For each earlier admitted response the verifier receives the
two measured operands from this original input. -/
def ThroughOperands (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (next : State → State → Prop) : Prop :=
  ThroughCheck tx coins i input coin h signature key fun a =>
    ∃ t, OperandPath tx i input h signature key a t ∧ next a t

/-- All admitted earlier responses reach constructor entry with
the measured verifier arguments. -/
theorem operands_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    ThroughOperands tx coins i input coin h signature key fun _ t =>
      OperandView t tx.body i input.scriptSig.code.val signature key := by
  have run := check_of_weight weight member selected spent unlock pk size same
  apply run.extend
  intro result a path _
  obtain ⟨t, operands⟩ := path.operands (Spend.TxLimits.of_weight weight member)
    selected unlock size
  exact ⟨t, operands, operands.reads unlock⟩

/-- The two helpers, measured operands and verifier context all
refer to the same paired execution on each scratch assignment. -/
theorem ThroughOperands.witness
    (run : ThroughOperands tx coins i input coin h signature key P)
    (first second third left right : Memory) :
    ∃ y result a t, VerifyRun tx coins i input coin h signature key
      first second third left right y result ∧
      CheckPath tx i input h signature key result a ∧
      OperandPath tx i input h signature key a t ∧ P a t := by
  obtain ⟨y, result, a, path, call, t, ops, next⟩ :=
    ThroughCheck.witness run first second third left right
  exact ⟨y, result, a, t, path, call, ops, next⟩

/-- The paired transfer retains the earlier checked client with
its original code, transaction and both argument slices. -/
theorem ThroughOperands.client
    (run : ThroughOperands tx coins i input coin h signature key P) :
    EngineWitness.KeyHash.CheckSigThroughIn
      (verifierMemory tx.body i input input.scriptSig.code.val h)
      i input.scriptSig.code.val h signature key fun a =>
        ∃ t, VerifierContext tx.body i input.scriptSig.code.val h signature key a t ∧
          P a t := by
  apply (ThroughCheck.client run).continueWith
  rintro _ _ _ _ ⟨t, path, next⟩
  exact ⟨t, path.context, next⟩

/-- A continuation may use both the entered handler and its
actual constructor call on each preceding response. -/
theorem ThroughOperands.extend
    (run : ThroughOperands tx coins i input coin h signature key P)
    (step : ∀ result a t, CheckPath tx i input h signature key result a →
      OperandPath tx i input h signature key a t → P a t → Q a t) :
    ThroughOperands tx coins i input coin h signature key Q := by
  apply ThroughCheck.extend run
  rintro result a call ⟨t, path, next⟩
  exact ⟨t, path, step result a t call path next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.operands_of_weight
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughOperands.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughOperands.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughOperands.extend

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
