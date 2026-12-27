import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Reject
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Start

/-!
  # The two results of CheckBlock in Core on RV64

  Checked claims:
  * `accepted`: the function returns true.
  * `Stage.refuse`: one of the four fixed rejections, seen from an earlier memory.
  * `remembered`: the function stores the flag for a block that has passed all checks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word} {params : PowParams} {b : BtcLean.Block} {post : State → Prop}
  {c : Nat}

set_option maxRecDepth 65536 in
/-- The function returns true. -/
theorem accepted (saved : Saved p lib cell r heap) (u2 : u 2 = r 2 - 368#64) (u20 : u 20 = cell)
    (kept : Keeps [3, 4] u r)
    (next : ∀ u, u 2 = r 2 - 368#64 → u 20 = cell → Keeps [3, 4] u r → u 24 = 1#64 →
      Leads p lib ⟨coreRV64CheckBlockBase + 216#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 52#64, u, heap⟩ post := by
  have code' := saved.code .checkBlock
  rv_run code' 216
  refine next _ ?_ ?_ ?_ ?_
  case refine_3 => rv_keeps
  all_goals rv_fact

/-- One of the four fixed rejections. -/
theorem Stage.refuse (site : Site p H params b r m) (cover : CheckCover p lib H)
    (stage : Stage p lib H cell c r m u heap) (f : Fault)
    (room : ∃ k, H.room m (k + (c + 4))) (u22 : f = .counts → u 22 = r 2 - 192#64)
    (u24 : f = .size → u 24 = 0#64)
    (next : ∀ u heap, Halted p lib H cell (c + 4) r m u heap → u 24 = 0#64 →
      RejectedState p H (r 11) 1#64 m heap →
      Leads p lib ⟨coreRV64CheckBlockBase + 216#64, u, heap⟩ post) :
    Leads p lib ⟨f.base, u, heap⟩ post := by
  have stack := site.stack
  have stackTaken := stage.step.owned site.stackTaken
  have stateGap := site.stateGap
  have refusing : Refusing p lib H cell r u heap :=
    ⟨stage.saved.host, stage.saved.code, cover, places stack stackTaken stateGap stage.fresh,
      stage.fresh, site.texts.frozen stage.later, stage.step.left room, stage.regs⟩
  have old := stage.saved.host
  refine (refused f refusing u22 u24).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, w2, w20, w24, kept, host, code, later, step, rejected⟩
  dsimp only at pc w2 w20 w24 kept host code later step rejected
  subst pc
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := old
  have saved := stage.saved.copied host code (step.copy (taken_part stackTaken
    (show Part (r 2 - 120#64, 120) _ by region))
    (by simpa using ⟨(stateGap.mono (by region)).symm, by region, by region, by region⟩))
    (fixed_copy later guardFixed)
  refine next w fin ⟨saved, w2, w20, kept, stage.later.trans later,
    stage.step.trans step (by simp) ?_⟩ w24 (rejected.before stage.step)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨.inl ⟨_, .inl rfl, .refl⟩, ?_, ?_, ?_⟩ <;>
    exact .inl ⟨(r 2 - 16752#64, 16752), by simp, by region⟩

set_option maxRecDepth 65536 in
/-- The block has passed all checks. If the caller has asked for the proof of work and for the
merkle root, the function sets the flag. -/
theorem remembered (site : Site p H params b r m) (stage : Stage p lib H cell c r m u heap)
    (wish : Wish r u)
    (plain : ∀ u, u 2 = r 2 - 368#64 → u 20 = cell → Keeps [3, 4] u r → u 24 = 1#64 →
      Leads p lib ⟨coreRV64CheckBlockBase + 216#64, u, heap⟩ post)
    (set : r 13 ≠ 0#64 → r 14 ≠ 0#64 → ∀ u fin, Saved p lib cell r fin → Later p heap fin →
      Changes [(r 10 + 104#64, 1)] heap fin →
      u 2 = r 2 - 368#64 → u 20 = cell → Keeps [3, 4] u r → u 24 = 1#64 →
      Leads p lib ⟨coreRV64CheckBlockBase + 216#64, u, fin⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 942#64, u, heap⟩ post := by
  have flagOwn := site.passed.own
  have flagGap := site.flagGap
  have stack := site.stack
  clear site
  obtain ⟨saved, ⟨u2, u9, u20, kept⟩, _, _, _⟩ := stage
  obtain ⟨u8, u18, u19⟩ := wish
  have still := saved
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have code' := code .checkBlock
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have old : Later p heap heap := .refl
  rv_run code' 52
  refine leads_branch (fun none => ?_) fun want => ?_
  · refine accepted still ?_ ?_ ?_ plain
    case refine_3 => rv_keeps
    all_goals rv_fact
  rv_run code' 52
  refine leads_branch (fun none => ?_) fun want' => ?_
  · refine accepted still ?_ ?_ ?_ plain
    case refine_3 => rv_keeps
    all_goals rv_fact
  rv_run code' 216
  refine set (by rv_fact) (by rv_fact) _ _ ?_ (by assumption) (by region) ?_ ?_ ?_ ?_
  case refine_1 => constructor <;> rv_fact
  case refine_4 => rv_keeps
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
