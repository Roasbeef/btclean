import SailExecuteKeyVerifyFlow

/-!
  # The paired verifier uses the actual comparison bit

  Read the selected branch from x10. Retain both original stack
  items on the returned state and the original caller memory.

  Checked claims:
  * Both verifier paths preserve the two original stack items.
  * The paired proof supplies the original verifier result for
    every admitted response.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live separate outside)
open EngineWitness.KeyHash (equalWindow TestedEqual VerifiedEqual)

set_option maxRecDepth 65536

variable {m stringScratch boxScratch : Memory} {sig h : List UInt8}
  {signature key : Script.Token} {s out u v y : State}

/-- The same caller and its two unlocking items survive the
particular paired returns, including all admitted spills. -/
theorem VerifyPath.checked (run : VerifyPath stringScratch boxScratch h key u y)
    (test : TestedEqual m sig h signature key v s out u) :
    VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch := by
  have result := run.client
  have kept : Core.Heap.Preserved live old 296 m y.mem :=
    test.kept.trans (fun _ _ held gap =>
      result.read (outside (by decide) (by decide) held gap)
        (outside (by decide) (by decide) held gap)
        (outside (by decide) (by decide) held gap)
        ((equalWindow 5 (by decide) 24 (by decide)).apart held)
        ((equalWindow 6 (by decide) 21 (by decide)).apart held))
  refine ⟨test, result, kept, ?_, test.first.keep result.slots (by decide) kept,
    test.second.keep result.slots (by decide) kept⟩
  refine ⟨(result.read ?_ ?_ ?_ ?_ ?_).trans test.main.1,
    (result.read ?_ ?_ ?_ ?_ ?_).trans test.main.2.1,
    (result.read ?_ ?_ ?_ ?_ ?_).trans test.main.2.2⟩
  all_goals apply separate <;> decide

/-- The returned bit determines the paired verifier branch.
Both runtime calls on mismatch have reachable replies, and all
admitted replies return through the paired epilogues. -/
theorem BooleanRecord.returned (done : BooleanRecord m sig h signature key v s out u)
    (stringScratch boxScratch : Memory) :
    VerifyFlow stringScratch boxScratch h key u (fun y =>
      VerifiedEqual m sig h signature key v s out u y stringScratch boxScratch) := by
  have test := done.test
  obtain ⟨cases, iff⟩ := test.placed.seen.2.2.2.2.2.2
  rcases cases with no | yes
  · have different : Hash160.hash160 key.data ≠ h := fun eq =>
      (by decide : (0 : Word) ≠ 1) (no.symm.trans (iff.mpr eq))
    obtain ⟨a, call⟩ := concatCall test.bit no test.code test.fields
    refine .inr ⟨different, a, call, call.reply stringScratch, fun b reply => ?_⟩
    obtain ⟨c, box⟩ := boxCall reply test.bit test.code test.fields
    have string := stringResponse reply
    refine ⟨string, c, box, box.reply boxScratch, fun back copy => ?_⟩
    obtain ⟨y, exit⟩ := verifyFailure copy reply test
    have error := boxResponse box copy
    have path : VerifyPath stringScratch boxScratch h key u y :=
      .inr ⟨different, a, b, c, back, call, string, box, error, exit⟩
    exact ⟨error, y, exit, path.checked test⟩
  obtain ⟨y, exit⟩ := verifySuccess test.bit test.code test.placed.saved.2.2.1 yes
  have path : VerifyPath stringScratch boxScratch h key u y := .inl ⟨iff.mp yes, exit⟩
  exact .inl ⟨iff.mp yes, y, exit, path.checked test⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.VerifyPath.checked
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.BooleanRecord.returned

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
