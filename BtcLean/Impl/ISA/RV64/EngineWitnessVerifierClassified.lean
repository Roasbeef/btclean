import BtcLean.Impl.ISA.RV64.EngineWitnessClassified

/-!
  # RV64 parser results at the CHECKSIG method or Boolean test

  Checked claims:
  * A matching key hash leads to the selected parser outcomes.
  * A parse error passes through both modeled services and the real
    interface test, then supplies zero without invoking the verifier.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- Successful parsing reaches the verifier. A failed parse returns
zero at the common test for every pair of runtime scratch choices. -/
theorem verifierClassified (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m body i sig h signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, Constructed b d ∧ ∃ z, Copied signature d z ∧
            ∃ r, Routed z r ∧ Classified signature key z r) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have data := verifierDataInstalled valid fit unlock size input
  apply CheckSigThroughIn.continueWith (verifierRouted bounds selected script unlock size same)
  rintro _ a _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, done, y, choice, b, back, d, built, z, copy, r, route⟩
  exact ⟨w, done, y, choice, b, back, d, built, z, copy, r, route,
    route.classified copy built back choice done entry.encoding.parser data⟩

/-- The selected input of a transaction in a block with permissible
weight reaches the same branch for all service scratch choices. -/
theorem verifierClassified_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, Constructed b d ∧ ∃ z, Copied signature d z ∧
            ∃ r, Routed z r ∧ Classified signature key z r) :=
  verifierClassified (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
