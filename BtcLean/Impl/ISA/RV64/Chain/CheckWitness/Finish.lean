import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Reject
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Start

/-!
  # The two results of CheckWitnessMalleation in Core on RV64

  Checked claims:
  * `accepted`: the function returns true for a block without witness data.
  * `remembered`: the function stores the flag for a block with the right commitment.
  * `Stage.refuse`: a rejection, seen from an earlier memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word} {b : BtcLean.Block} {c segwit height : Nat}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The function returns true. -/
theorem accepted (stage : Stage p lib H cell c r m u heap)
    (next : ∀ u, Halted p lib H cell c r m u heap → FreshState p H (r 12) heap → u 8 = 1#64 →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 332#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 206#64, u, heap⟩ post := by
  have code' := stage.saved.code .checkWitnessMalleation
  obtain ⟨saved, ⟨u2, u8, u9, u18, kept⟩, later, step, fresh⟩ := stage
  rv_run code' 332
  refine next _ ⟨saved, ?_, ?_, ?_, later, step⟩ fresh ?_
  case refine_3 => rv_keeps
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function stores the flag. -/
theorem remembered (site : Site p H segwit height b r m) (stage : Stage p lib H cell c r m u heap)
    (next : ∀ u fin, Saved p lib cell r fin → Later p heap fin →
      Changes [(r 10 + 105#64, 1)] heap fin → readLE fin (r 10 + 105#64) 1 = 1#64 →
      u 2 = r 2 - 304#64 → u 18 = cell → Keeps untouched u r → u 8 = 1#64 →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 332#64, u, fin⟩ post) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 754#64, u, heap⟩ post := by
  have flagOwn := site.flag.own
  have flagGap := site.flagGap
  have stack := site.stack
  clear site
  obtain ⟨saved, ⟨u2, u8, u9, u18, kept⟩, _, _, _⟩ := stage
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := saved
  have code' := code .checkWitnessMalleation
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have old : Later p heap heap := .refl
  rv_run code' 332
  refine next _ _ ?_ (by assumption) (by region) (by rv_fact; rfl) ?_ ?_ ?_ ?_
  case refine_1 => constructor <;> rv_fact
  case refine_4 => rv_keeps
  all_goals rv_fact

/-- A rejection. -/
theorem Stage.refuse (site : Site p H segwit height b r m) (cover : RejectCover p lib H)
    (stage : Stage p lib H cell c r m u heap) (f : Fault) (room : ∃ k, H.room m (k + (c + 7)))
    (next : ∀ u heap, Halted p lib H cell (c + 7) r m u heap → u 8 = 0#64 →
      RejectedState p H (r 12) 5#64 m heap →
      Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 332#64, u, heap⟩ post) :
    Leads p lib ⟨f.base, u, heap⟩ post := by
  have stack := site.stack
  have stackTaken := stage.step.owned site.stackTaken
  have stateGap := site.stateGap
  have regs := stage.regs
  have refusing : Refusing p lib H cell r u heap :=
    ⟨stage.saved.host, stage.saved.code, cover, stack, stackTaken, stateGap, stage.fresh,
      site.texts.frozen stage.later, stage.step.left room, regs.u2, regs.u8, regs.u18, regs.kept⟩
  have old := stage.saved.host
  refine (refused f refusing).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, w2, w18, w8, kept, host, code, later, step, rejected⟩
  dsimp only at pc w2 w18 w8 kept host code later step rejected
  subst pc
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := old
  have saved := stage.saved.copied host code (step.copy (taken_part stackTaken
    (show Part (r 2 - 72#64, 72) _ by region))
    (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩))
    (fixed_copy later guardFixed)
  refine next w fin ⟨saved, w2, w18, kept, stage.later.trans later,
    stage.step.trans step (by simp) ?_⟩ w8 (rejected.before stage.step)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inl ⟨_, .inl rfl, .refl⟩, .inl ⟨(r 2 - 16688#64, 16688), by simp, by region⟩⟩

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
