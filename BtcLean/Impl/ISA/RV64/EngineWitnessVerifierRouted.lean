import BtcLean.Impl.ISA.RV64.EngineWitnessRouteInputs

/-!
  # The linked RV64 method and allocator entries from selected inputs

  Checked claims:
  * The checked branch supplies both slice headers of the local verifier.
  * Each linked call retains the selected transaction and actual parser result.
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

variable {y b d z r : State}

/-- Both actual slice headers in the verifier point to the selected
unlocking payloads, including the full signature's final method byte. -/
theorem Routed.slices (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) (ok : z.regs 13 = 0) :
    ParserSlice m r.mem (readLE r.mem (r.regs 10 + 64) 8)
        (readLE r.mem (r.regs 10 + 64 + 8) 8) key.data ∧
    ParserSlice m r.mem (readLE r.mem (r.regs 10 + 16) 8)
        (readLE r.mem (r.regs 10 + 16 + 8) 8) signature.data := by
  obtain ⟨call, _, _, ⟨sigPtr, sigLen, _⟩, _, ⟨keyPtr, keyLen, _⟩, _⟩ :=
    route.receiver copy built back run ok
  rw [show ∀ x : Word, x + 0 = x from fun x => BitVec.add_zero x] at sigPtr keyPtr
  rw [keyPtr, keyLen, sigPtr, sigLen, call.2.2.2.2.2]
  exact copy.slices built back choice run entry

/-- All three parse outcomes lead to the actual method entry or the
allocation request, with the two input scripts and selected engine. -/
theorem verifierRouted (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m body i sig h signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y ∧
            ∃ b, VerifierRecord t w y b ∧ ∃ d, Constructed b d ∧ ∃ z, Copied signature d z ∧
            ∃ r, Routed z r) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨ok, images⟩ := verifierInstalled valid fit unlock size input
  have code := routeCode ok images (verifierDataInstalled valid fit unlock size input)
    (verifierExtrasInstalled valid fit unlock size input)
  apply CheckSigThroughIn.continueWith (verifierCopied bounds selected script unlock size same)
  rintro _ a _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, done, y, choice, b, back, d, built, z, copy⟩
  have hold := (entry.encoding.parser.kept.trans (built.kept back choice done)).trans copy.kept
  exact ⟨w, done, y, choice, b, back, d, built, z, copy, copy.route (code.after hold)⟩

/-- A selected input in a block within the weight bound reaches the
same checked call for every primitive scratch choice. -/
theorem verifierRouted_of_weight {b : BtcLean.Block} {tx : Tx}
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
            ∃ r, Routed z r) :=
  verifierRouted (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
