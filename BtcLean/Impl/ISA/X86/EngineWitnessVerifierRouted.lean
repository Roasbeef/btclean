import BtcLean.Impl.ISA.X86.EngineWitnessVerifierCopied
import BtcLean.Impl.ISA.X86.EngineWitnessRouteReceiver

/-!
  # The selected x86-64 CHECKSIG calls

  Checked claims:
  * With a matching key hash the caller invokes the verifier if
    both operands parse, or requests a script-error allocation.
  * The linked calls use the actual receiver and parsed interface.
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

/-- The matching caller reaches verification or allocation according to
the actual parse result, for all prior primitive scratch choices. -/
theorem verifierRouted (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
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
            ∃ r, Routed q r) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have code := routeCode (verifierInstalled valid fit unlock size input).1
    (verifierDataInstalled valid fit unlock size input)
    (verifierExtrasInstalled valid fit unlock size input)
  apply CheckSigThroughIn.continueWith (verifierCopied bounds selected script unlock size same)
  rintro _ _ _ _ _ ⟨v, out, t, result, method, entry, run⟩
  refine ⟨v, out, t, result, method, entry, run.continueWith ?_⟩
  rintro _ ⟨w, done, y, choice, b, back, d, built, q, copy⟩
  have hold := entry.encoding.parser.kept.trans ((built.kept back choice done).trans copy.kept)
  exact ⟨w, done, y, choice, b, back, d, built, q, copy, copy.route (code.after hold)⟩

/-- A selected transaction in a weight-bounded block reaches one
of the two actual calls with the same inputs. -/
theorem verifierRouted_of_weight {b : BtcLean.Block} {tx : Tx}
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
            ∃ r, Routed q r) :=
  verifierRouted (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
