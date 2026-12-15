import BtcLean.Impl.ISA.X86.EngineWitnessSigRejected

/-!
  # The two branches of the x86-64 P2PKH parser

  Checked claims:
  * A successful parse reaches the actual signature verifier.
  * A failed parse returns error 10 through the public Execute
    link for every choice of admitted scratch memory.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}





/-- A successful parse leads to the linked verifier. A failed parse
returns error 10 to the original caller, for all runtime scratch choices. -/
theorem verifierRejected (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v out t result method,
        KeyParserEntry m body i sig h signature key s v out t result method ∧
        Parsed out result method signature key (fun u => ∃ w,
          ParseReturned out u w method signature key ∧ ∃ y, VerifierSelected out w y ∧
            ∃ b, VerifierRecord out y b ∧ ∃ d, Constructed b d ∧ ∃ q, Copied signature d q ∧
            ∃ r, Routed q r ∧ ClassifiedThrough signature key q r (fun e =>
              ∃ f last, SigStep m i sig h s e f last ∧
                VerifierRejected m last)) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit unlock size input).1
  apply CheckSigThroughIn.continueWith (verifierStored bounds selected script unlock size same)
  rintro _ _ _ _ _ ⟨v, out, t, result, method, entry, run⟩
  refine ⟨v, out, t, result, method, entry, run.continueWith ?_⟩
  rintro _ ⟨w, done, y, choice, b, back, d, built, q, copy, r, route, prior⟩
  refine ⟨w, done, y, choice, b, back, d, built, q, copy, r, route, prior.continueWith ?_⟩
  rintro e ⟨f, last, reached⟩
  exact ⟨f, last, reached, reached.reject ok unlock size⟩

/-- A selected input of a transaction within the block weight bound
reaches the same verification call or public rejection. -/
theorem verifierRejected_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun s =>
      ∃ v out t result method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key s v out t result method ∧
        Parsed out result method signature key (fun u => ∃ w,
          ParseReturned out u w method signature key ∧ ∃ y, VerifierSelected out w y ∧
            ∃ b, VerifierRecord out y b ∧ ∃ d, Constructed b d ∧ ∃ q, Copied signature d q ∧
            ∃ r, Routed q r ∧ ClassifiedThrough signature key q r (fun e =>
              ∃ f last, SigStep m i input.scriptSig.code.val h s e f last ∧
                VerifierRejected m last)) :=
  verifierRejected (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
