import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Reject
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Start

/-!
  # The two results of CheckBlock in Core on x86-64

  Checked claims:
  * `accepted`: the function returns true.
  * `Stage.refuse`: one of the four fixed rejections, seen from an earlier memory.
  * `remembered`: the function stores the flag for a block that has passed all checks.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later RejectedState taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckBlock (Fault)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs : Word} {params : PowParams} {b : BtcLean.Block} {post : State → Prop}
  {c : Nat} {g : Flags}

/-- The function returns true. -/
theorem accepted (code : Linked p CoreBlockAMD64.image heap) (u4 : u 4 = r 4 - 344#64)
    (df : Forward u) (next : ∀ u g, u 4 = r 4 - 344#64 → Forward u → u 14 = 1#64 →
      Leads p lib ⟨coreAMD64CheckBlockBase + 64#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 50#64, u, g, heap, fs⟩ post := by
  have code' := code .checkBlock
  x_run code' 64
  refine next _ _ ?_ ?_ ?_ <;> x_fact

/-- One of the four fixed rejections. -/
theorem Stage.refuse (host : Host p lib fs) (site : Site p H params b r m)
    (cover : RootCheckCover p lib H) (stage : Stage p H fs c r m u heap) (f : Fault)
    (room : ∃ k, H.room m (k + (c + 4)))
    (spot : f = .counts → readLE heap (r 4 - 344#64) 8 = r 4 - 136#64)
    (u14 : f = .size → u 14 = 0#64)
    (next : ∀ u g heap, InsertSaved p fs r m heap → Refused p H (c + 4) (ranges r) r m u heap →
      Leads p lib ⟨coreAMD64CheckBlockBase + 64#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨faultBase f, u, g, heap, fs⟩ post := by
  have stack := site.stack
  have stackTaken := stage.step.owned site.stackTaken
  have stateGap := site.stateGap
  have start : Refusing p H r u heap :=
    refusing stack stackTaken stateGap stage.fresh stage.saved.code
      (site.texts.frozen stage.later) (stage.step.left room) stage.regs
  refine from_there (refused host cover start f spot u14) ?_
  rintro w g fin ⟨w4, w14, df, code, later, step, rejected⟩
  refine next w g fin ?_ ⟨w4, w14, df, code, stage.later.trans later,
    stage.step.trans step (by simp) ?_, rejected.before stage.step⟩
  · exact stage.saved.copied host later (step.copy (taken_part stackTaken
      (show Part (r 4 - 64#64, 72) _ by region))
      (by simpa using ⟨(stateGap.mono (by region)).symm, by region, by region, by region⟩))
  simp only [desk, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨.inl ⟨_, .inl rfl, .refl⟩, ?_, ?_, ?_⟩ <;>
    exact .inl ⟨(r 4 - 16744#64, 16744), by simp, by region⟩

set_option maxRecDepth 65536 in
/-- The block has passed all checks. If the caller has asked for the proof of work and for the
merkle root, the function sets the flag. -/
theorem remembered (host : Host p lib fs) (site : Site p H params b r m)
    (stage : Stage p H fs c r m u heap) (wish : Wish r u) (u3 : u 3 = r 7)
    (plain : ∀ u g, u 4 = r 4 - 344#64 → Forward u → u 14 = 1#64 →
      Leads p lib ⟨coreAMD64CheckBlockBase + 64#64, u, g, heap, fs⟩ post)
    (set : (r 1).setWidth 8 ≠ 0#8 → (r 8).setWidth 8 ≠ 0#8 → ∀ u g fin,
      InsertSaved p fs r m fin → Later (user p) heap fin → Changes [(r 7 + 104#64, 1)] heap fin →
      u 4 = r 4 - 344#64 → Forward u → u 14 = 1#64 →
      Leads p lib ⟨coreAMD64CheckBlockBase + 64#64, u, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 1443#64, u, g, heap, fs⟩ post := by
  have flagOwn := site.passed.own
  change Owned (reads p) (writes p) 1 _ at flagOwn
  have flagGap := site.flagGap
  have stack := site.stack
  clear site
  obtain ⟨saved, ⟨u4, u5, df⟩, _, _, _⟩ := stage
  obtain ⟨u12, u13⟩ := wish
  have still := saved
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .checkBlock
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have old : Later (user p) heap heap := .refl
  x_run code' 50
  refine leads_branch (fun none => ?_) fun want => ?_
  · exact accepted code u4 df plain
  x_run code' 50
  refine leads_branch (fun none => ?_) fun want' => ?_
  · exact accepted code u4 df plain
  x_run code' 50
  refine accepted ?_ u4 df fun w g w4 df w14 => set (u12 ▸ want) (u13 ▸ want') w g _ ?_
    (by assumption) (by region) w4 df w14
  · assumption
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
