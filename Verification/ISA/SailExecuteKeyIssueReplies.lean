import SailExecuteKeyIssuePath

/-!
  # Both response functions and the original checked client

  A witness on each scratch proves that neither service is
  vacuous. Each other admitted response at the same request is
  identical because the two original functions are deterministic.

  Checked claims:
  * All admitted replies retain the paired continuation.
  * The ordinary classifier receives the same states.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open EngineWitness.KeyHash (issueReply ClassifyCall classReply ClassifiedThrough)

set_option maxRecDepth 65536

variable {signature key : Script.Token} {z r : State} {P Q : State → Prop}

/-- Extend a failed-parse continuation with both actual service
states and the corresponding paired paths. -/
theorem Issues.extend (run : Issues signature z r P)
    (step : ∀ {scratch temp v q p e},
      IssuePath signature z r scratch temp v q p e → P e → Q e) :
    Issues signature z r Q := by
  intro scratch temp
  obtain ⟨v, q, p, e, path, next⟩ := run scratch temp
  exact ⟨v, q, p, e, path, step path next⟩

/-- Each real allocation answer reaches the classifier with the
same fresh object. Every admitted classifier answer then resumes
the paired handler with a zero signature result. -/
theorem Issues.responses (run : Issues signature z r P) (scratch temp : Memory) :
    (∃ v, issueReply scratch r = some v) ∧
    ∀ v, issueReply scratch r = some v →
      ∃ q, ClassifyCall v q ∧ Relation.ReflTransGen (PairedIn ram RouteImages) v q ∧
        (∃ p, classReply temp q = some p) ∧
        ∀ p, classReply temp q = some p →
          ∃ e, IssuePath signature z r scratch temp v q p e ∧ e.regs 10 = 0 ∧ P e := by
  obtain ⟨v, q, p, e, path, next⟩ := run scratch temp
  refine ⟨⟨v, path.fresh.reply⟩, ?_⟩
  intro v' actual
  obtain rfl := Option.some.inj (actual.symm.trans path.fresh.reply)
  refine ⟨q, path.call, path.jump, ⟨p, path.answer.reply⟩, ?_⟩
  intro p' response
  obtain rfl := Option.some.inj (response.symm.trans path.answer.reply)
  exact ⟨e, path, path.skip.result.1, next⟩

/-- The checked continuation uses the same parser decision, measured
method or issue, replies and final handler state. -/
theorem RouteView.classified {body : TxBody} {i : Nat} {h : List UInt8} {method : UInt8}
    (view : RouteView z r body i h signature key method)
    (failed : z.regs 13 ≠ 0 → Issues signature z r P) :
    ClassifiedThrough signature key z r P := by
  refine ⟨view.accepted, ?_⟩
  split
  · rename_i ok
    exact (view.verify ok).1
  rename_i bad
  obtain ⟨_, issue, _, _, _, _, reject⟩ := view.issue bad
  refine ⟨issue, reject, fun scratch temp => ?_⟩
  obtain ⟨v, q, p, e, path, next⟩ := failed bad scratch temp
  exact ⟨v, q, p, e, path.fresh, path.call, path.answer, path.skip, next⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Issues.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Issues.responses
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.RouteView.classified

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
