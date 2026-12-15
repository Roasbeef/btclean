import BtcLean.Impl.ISA.RV64.EngineWitnessSigContinue
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierClassified

/-!
  # Selected RV64 CHECKSIG parse result at Step

  Checked claims:
  * A failed parse leaves the actual false slot and returns to
    the Step depth test at the end of the locking script.
  * Successful parsing still reaches the linked verifier.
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
to Step with one empty slice for every pair of runtime scratch choices. -/
theorem verifierStored (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m body i sig h signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, Constructed b d ∧ ∃ z, Copied signature d z ∧
            ∃ r, Routed z r ∧ ClassifiedThrough signature key z r (fun e =>
              ∃ f result, SigStep m i sig h a e f result)) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit unlock size input).1
  apply CheckSigThroughIn.continueWith (verifierClassified bounds selected script unlock size same)
  rintro _ a call code ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, done, y, choice, b, back, d, built, z, copy, r, route, prior⟩
  refine ⟨w, done, y, choice, b, back, d, built, z, copy, r, route, prior.extend ?_⟩
  intro scratch temp v' q p e issue fresh classify answer skip
  have keep := skip.retained answer classify fresh issue
  have orig := copy.origin built back choice done entry.encoding.parser call (e := e) keep
  exact skip.step orig call code ok size

/-- The selected input of a transaction in a block with permissible
weight reaches the same branch for all service scratch choices. -/
theorem verifierStored_of_weight {b : BtcLean.Block} {tx : Tx}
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
            ∃ r, Routed z r ∧ ClassifiedThrough signature key z r (fun e =>
              ∃ f result, SigStep m i input.scriptSig.code.val h a e f result)) :=
  verifierStored (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
