import SailVerifySequenceReply
import SailVerifySequenceText

/-!
  # Paired RV64 client paths across external services

  The concrete verifier permits execution only in its image list.
  An external service preserves that entire list. Its entry PC is
  even, so the preceding decoded jump has an aligned successor.

  Checked claims:
  * Checked instructions between the service calls retire in Sail.
  * A checked final segment includes a paired return to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open VerifySequencePool (Images permissions respond)

variable {s t : State}

/-- The local client alternates checked instructions with concrete service calls. -/
abbrev Across := Relation.ReflTransGen fun a b => CheckedStep permissions a b ∨ External a b

/-- A paired client step retires in both machines. The only other
edge is an explicit response of the external service. -/
abbrev PairedPath :=
  Relation.ReflTransGen fun a b => PairedIn permissions Images a b ∨ External a b

/-- The final segment has no service calls, and ends by retiring
the actual return instruction in both machines. -/
def PairedRun (s : State) (post : State → Prop) : Prop :=
  ∃ last, PairedPath s last ∧ PairedReturnIn permissions Images last post

/-- Every checked client prefix needs only ordinary instruction edges. -/
theorem checked (run : CheckedTrace permissions s t) : Across s t :=
  Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ run

private theorem within :
    permissions.Within (withinImages permissions Images) := by
  refine ⟨fun x ex => ?_, fun _ h => h, fun _ h => h⟩
  obtain ⟨a, code, part, lo, hi⟩ := ex.2.2
  exact ⟨a, code, part, ex, lo, hi⟩

/-- The initial PC of a path is aligned if the final one is.
Service requests and fetched instructions both start at even addresses. -/
theorem aligned (run : Across s t) (even : t.pc.toNat % 2 = 0) : s.pc.toNat % 2 = 0 := by
  induction run with
  | refl => exact even
  | tail _ step ih => exact ih (step.elim And.left External.even)

/-- The complete image set survives the service boundaries, and
Sail agrees on each client segment ending at an aligned PC. -/
theorem paired (loaded : Loaded permissions Images s.mem) (run : Across s t) :
    Loaded permissions Images t.mem ∧ (t.pc.toNat % 2 = 0 → PairedPath s t) := by
  induction run with
  | refl => exact ⟨loaded, fun _ => .refl⟩
  | tail _ last ih =>
    rcases last with one | service
    · have step := CheckedTrace.mono (Relation.ReflTransGen.single one) within
      refine ⟨ih.1.after step, fun aligned => (ih.2 one.1).trans ?_⟩
      exact Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _
        (paired_segment_closed VerifySequencePool.ordinary gap ih.1 step aligned)
    refine ⟨?_, fun _ => (ih.2 service.even).tail (.inr service)⟩
    intro a code mem
    obtain ⟨ex, mapped, cert⟩ := ih.1 a code mem
    exact ⟨ex, service.keeps.mapped ex.2 mapped, cert⟩

/-- A checked path with a final return admits the matching Sail
execution between the same service calls, including its final RET. -/
theorem finish {post : State → Prop} (loaded : Loaded permissions Images s.mem)
    (run : Across s t) (done : Returns permissions t post) : PairedRun s post := by
  obtain ⟨before, after, path, ret, last, result⟩ := done
  have even := aligned (checked path) last.1
  obtain ⟨images, trace⟩ := paired loaded run
  refine ⟨t, trace even, paired_end_closed VerifySequencePool.ordinary gap images
    ⟨before, after, path.mono within, ret, ?_, result⟩⟩
  obtain ⟨pc, op, n, dec, span, ok, step⟩ := last
  exact ⟨pc, op, n, dec, span.mono within.1, ok.mono within, step⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.finish

end BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence
