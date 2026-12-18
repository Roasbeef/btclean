import SailExecuteKeyBuildReturn

/-!
  # The actual verifier and constructor returns

  Thread the selected arm through the constructor's return. Each
  checked and paired segment has the same initial and final state.

  Checked claims:
  * The verifier record and the published output follow the
    same branch on the selected input.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open EngineWitness (separate)
open EngineWitness.KeyHash (ParserEntry ParseReturned VerifierSelected VerifierRecord recordKept)

set_option maxRecDepth 65536

variable {m : Memory} {body : TxBody} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {a s t u w y b : State} {method : UInt8}

/-- The returned record supplies the verifier's saved link and
the exact error pair for the paired return to the handler. -/
theorem finishRecord (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    ∃ d, EngineWitness.KeyHash.Constructed b d ∧ ConstructorReturn b d := by
  have initial := (entry.code (base := btcdRV64NewBaseSigVerifierBase)
    (bytes := btcdRV64NewBaseSigVerifier) 7 rfl).after run.start.1.kept
  rw [← run.regs.2.2.2.1, ← choice.mem] at initial
  have code := initial.after (recordKept back.frame)
  obtain ⟨pc, top, _, _, _, tag, obj⟩ := back.2
  obtain ⟨c, start, blank⟩ := clearOutput code pc top
  apply leaveConstructor blank start code
  · exact (back.frame _ _ (separate (by decide) (by decide) (by decide))).trans choice.links.2.1
  rw [tag, obj]
  split
  · exact fun _ => rfl
  intro bad
  exact (by decide : btcdRV64ErrorStringITabBase ≠ 0) bad |>.elim

/-- The same arm supplies both the record return and the complete
constructor output in the original checked and paired traces. -/
def BuildPath (t w y b d : State) : Prop :=
  VerifierSelected t w y ∧ VerifierSteps w y ∧
  VerifierRecord t w y b ∧ RecordReturn y b ∧
  EngineWitness.KeyHash.Constructed b d ∧ ConstructorReturn b d

/-- Every prior key and signature service combination reaches the
actual constructor return on the original selected input. -/
theorem buildVerifier (ret : ParserReturn t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ y b d, BuildPath t w y b d := by
  obtain ⟨y, choice, beginPath⟩ := selectVerifier ret.1 entry unlock size
  obtain ⟨b, back, recordPath⟩ := buildRecord choice ret.1 entry
  obtain ⟨d, built, paired⟩ := finishRecord back choice ret.1 entry
  exact ⟨y, b, d, choice, beginPath, back, recordPath, built, paired⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.finishRecord
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.buildVerifier

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
