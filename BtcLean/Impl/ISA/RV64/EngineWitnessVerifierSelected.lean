import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierChoice

/-!
  # The selected RV64 signature verifier before writing its result

  Checked claims:
  * A parse error selects the clearing path. Successful parsing
    gives the caller its original full locking program.
  * Both paths reach the first instruction of result preparation.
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

variable {y : State}

/-- A successful parse identifies the entire locking program through
the reached pointer. Its length and capacity are both twenty-five. -/
theorem VerifierSelected.program (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (size : h.length = 20) (ok : w.regs 11 = 0) :
    y.regs 7 = 25 ∧ y.regs 24 = 25 ∧
    ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
      y.mem (y.regs 6 + word j) = (Script.payToPubKeyHashScript h)[j].toBitVec := by
  have arm := choice.arm.2.2
  rw [ite_eq_left (decide_eq_true ok)] at arm
  refine ⟨arm.2.2.2.1, arm.2.2.2.2.1, ?_⟩
  rw [arm.2.2.1, choice.mem]
  exact run.locking entry size

/-- The selected input reaches the error or success preparation
through the checked branch on the returned interface tag. -/
theorem verifierSelected (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m body i sig h signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y) := by
  apply CheckSigThroughIn.continueWith (verifierReturned bounds selected script unlock size same)
  rintro _ a _ _ ⟨s, t, u, out, method, entry, run⟩
  exact ⟨s, t, u, out, method, entry,
    run.continueWith (fun _ ⟨w, done⟩ =>
      ⟨w, done, done.choose entry.encoding.parser unlock size⟩)⟩

/-- A selected input in a block within the weight bound reaches the
same checked selection for every primitive scratch choice. -/
theorem verifierSelected_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun a =>
      ∃ s t u out method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key a s t u out method ∧
        Parsed t out method signature key (fun v => ∃ w,
          ParseReturned t v w method signature key ∧ ∃ y, VerifierSelected t w y) :=
  verifierSelected (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
