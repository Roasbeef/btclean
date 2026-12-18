import SailExecuteKeyReplyThrough
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierRecord

/-!
  # The paired branch on the parser error tag

  On success the active script array supplies the second script.
  The failed path keeps the error words loaded by the parser.

  Checked claims:
  * The paired verifier selects its record-building block from
    the actual parser return and receiver.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram ordinary below)
open Spend (PushSequence keyParses signatureParses)
open Execute (selectScript)
open EngineWitness.KeyHash (ParserEntry parserSP ParseReturned VerifierSelected)

set_option maxRecDepth 65536

variable {m : Memory} {body : TxBody} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {a s t u w : State} {method : UInt8}

/-- Each segment in the enclosing parser uses the linked verifier text. -/
abbrev VerifierSteps (w y : State) : Prop :=
  Relation.ReflTransGen (PairedIn ram
    (singleImageFamily btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier)) w y

/-- The returned tag selects either the actual second script in
the receiver or the linked error block in both models. -/
theorem selectVerifier (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ y, VerifierSelected t w y ∧ VerifierSteps w y := by
  obtain ⟨pc, top, _, mem, _, tag, obj⟩ := run.regs
  obtain ⟨fixed, current⟩ := run.fixed entry
  obtain ⟨hdr, _, lk, sep⟩ := fixed.scripts size
  obtain ⟨saved, links⟩ := run.caller entry.path
  have code := (entry.code (base := btcdRV64ParseBaseSigVerifierBase)
    (bytes := btcdRV64ParseBaseSigVerifier) 6 rfl).after run.start.1.kept
  rw [← mem] at code
  have stack : w.regs 2 = parserSP := top
  obtain ⟨y, path, eq, arm⟩ :=
    selectScript (p := parseVerifierText) code.1 (restricted code.2.1) stack (below (by decide))
    (by decide) (saved.2.2.2.2.2.2.trans entry.engine) saved.2.2.2.2.1 saved.2.2.2.2.2.1
    (entry.prefixFits unlock) (heapRead (by decide) (by decide)) (by decide)
    (pair := EngineWitness.window 1) (heapRead (by decide) (by decide)) (by decide)
    hdr.1 hdr.2.1 current sep lk.1 lk.2.1 lk.2.2 _ tag obj
  rw [← pc] at path
  have even : y.pc.toNat % 2 = 0 := by
    have branch := arm.2.2
    split at branch <;> rw [branch.1] <;> decide
  have paired := oneSegment parseVerifierFetches ordinary code.2.1 code.1 path even
  refine ⟨y, ⟨path.mono (textAllowed _ _), eq, ?_,
    eq.symm ▸ saved, eq.symm ▸ links⟩, paired⟩
  have check : decide (w.regs 11 = 0) =
      (keyParses key.data && signatureParses signature.data.dropLast) := by
    rw [tag]
    cases keyParses key.data <;> cases signatureParses signature.data.dropLast <;> decide
  rw [check]
  exact arm

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.selectVerifier

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
