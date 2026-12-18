import SailExecuteKeyReplySplit
import BtcLean.Impl.ISA.RV64.EngineWitnessParseReturn

/-!
  # The checked key and signature parser return

  Reload the saved link on each arm. The result distinguishes
  the real saved method from the error interface, including
  when the supplied method byte is zero.

  Checked claims:
  * Each parser exit returns to the same verifier caller with
    the exact method and error words in both models.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.Split (regs)
open PushFixture (ram below)
open EngineWitness (Segment)
open Execute (parseError parseResult ParseRegisters)
open EngineWitness.KeyHash (ParserEntry encodingSP ParseExit ParseReturned parseIssue verifierData)
open Spend (keyParses signatureParses)

set_option maxRecDepth 65536

variable {m : Memory} {body : TxBody} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {a s t u : State} {method : UInt8}

/-- The actual parser epilogue returns to the enclosing verifier
on either failure and on success. Both models use the same RET. -/
def ParserReturn (t y z : State) (method : UInt8) (signature key : Script.Token) : Prop :=
  ParseReturned t y z method signature key ∧
    PairedReturn ram btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey y (· = z)

/-- The linked error words or the saved method reach the original
caller at +134 for the branch selected by these parser answers. -/
theorem parserReturn (start : ParseExit t method signature key u)
    (entry : ParserEntry m body i sig h signature key a s t)
    (loaded : Segment.Installed m verifierData) :
    ∃ w, ParserReturn t u w method signature key := by
  have held := start.1
  have issue := parseIssue loaded (entry.kept.trans held.kept)
  have code := (entry.code (base := btcdRV64ParseBaseSigAndPubkeyBase)
    (bytes := btcdRV64ParseBaseSigAndPubkey) 5 rfl).after held.kept
  obtain ⟨saved, _, _, _, _, _, _, _, _, value⟩ := held.saved
  have link : readLE u.mem encodingSP 8 = btcdRV64ParseBaseSigVerifierBase + 134 :=
    saved.trans entry.path.links.1
  have run : RunToRet (some parseValuesText) u
      (ParseRegisters u.mem encodingSP (u.regs 27)
        (keyParses key.data && signatureParses signature.data.dropLast) method) := by
    have branch := start.2.2
    cases ok : keyParses key.data <;> simp only [ok, ↓reduceIte,
      Bool.false_and, Bool.true_and] at branch ⊢
    · have err := parseError (p := parseValuesText) (.inr rfl) code.1 (restricted code.2.1)
        held.stack (below (by decide)) (by decide) link ⟨by decide, below (by decide)⟩
        ⟨by decide, below (by decide)⟩ issue.1 issue.2.1 method
      rw [← branch] at err
      exact err
    have ans := parseResult (p := parseValuesText) code.1 (restricted code.2.1) held.stack
      (below (by decide))
      (by decide) link ⟨by decide, below (by decide)⟩ ⟨by decide, below (by decide)⟩
      issue.1 issue.2.1 method value _ branch.2
    rw [← branch.1] at ans
    exact ans
  obtain ⟨before, w, path, op, step, regs⟩ := run
  have mem : w.mem = u.mem := regs.2.2.2.1
  obtain ⟨checked, paired⟩ := returnPair (t := w) parseValuesFetches code.2.1 code.1
    ⟨before, w, path, op, step, rfl⟩
  exact ⟨w, ⟨start, mem.symm ▸ issue, checked, regs⟩, paired⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.parserReturn

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
