import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Dropped
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Start

/-!
  # The two results of CheckWitnessMalleation of Core on x86-64

  Checked claims:
  * `accepted`: the function returns true for a block without witness data.
  * `remembered`: the function stores the flag for a block with the right commitment.
  * `Stage.refuse`: a rejection, seen from an earlier memory.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Later RejectedState changes_copy changes_frozen
  taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Fault)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m heap : Memory}
  {r u : Nat → Word} {g : Flags} {b : BtcLean.Block} {c segwit height : Nat} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The function returns true. -/
theorem accepted (stage : Stage p H fs c r m u heap)
    (next : ∀ u g, Halted p H fs 1#64 c r m u heap → FreshState (user p) H (r 2) heap →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 402#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 240#64, u, g, heap, fs⟩ post := by
  have code' := stage.saved.code .checkWitnessMalleation
  obtain ⟨saved, ⟨u3, u4, u5, df⟩, later, step, fresh⟩ := stage
  x_run code' 402
  exact next _ _ ⟨saved, by x_fact, by x_fact, by x_fact, later, step⟩ fresh

set_option maxRecDepth 65536 in
/-- The function stores the flag. -/
theorem remembered (site : Site p H segwit height b r m) (host : Host p lib fs)
    (stage : Stage p H fs c r m u heap)
    (next : ∀ u g fin, InsertSaved p fs r m fin → Later (user p) heap fin →
      Changes [(r 7 + 105#64, 1)] heap fin → readLE fin (r 7 + 105#64) 1 = 1#64 →
      u 4 = r 4 - 328#64 → Forward u → u 0 = 1#64 →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 402#64, u, g, fin, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 834#64, u, g, heap, fs⟩ post := by
  have flagOwn : Owned (reads p) (writes p) 1 (r 7 + 105#64, 1) := site.flag.own
  have flagGap := site.flagGap
  have stack := site.stack
  clear site
  obtain ⟨saved, ⟨u3, u4, u5, df⟩, _, _, _⟩ := stage
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code := saved.code
  have code' := code .checkWitnessMalleation
  have later : Later (user p) heap heap := .refl
  x_run code' 402
  have changes : Changes [(r 7 + 105#64, 1)] heap (storeLE 1 heap (r 7 + 105#64) 1#64) := by region
  refine next _ _ _ (saved.copied host (changes_frozen changes (by simpa using flagOwn.write))
    (changes_copy changes (by simpa using by region))) (by assumption) changes (by x_fact; rfl)
    ?_ ?_ ?_
  all_goals x_fact

/-- A rejection. -/
theorem Stage.refuse (site : Site p H segwit height b r m) (host : Host p lib fs)
    (cover : WitnessCover p lib H) (stage : Stage p H fs c r m u heap) (f : Fault)
    (room : ∃ k, H.room m (k + (c + 7)))
    (next : ∀ u g heap, Halted p H fs 0#64 (c + 7) r m u heap →
      RejectedState (user p) H (r 2) 5#64 m heap →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 402#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨faultBase f, u, g, heap, fs⟩ post := by
  have stack := site.stack
  have stackTaken := stage.step.owned site.stackTaken
  have stateGap := site.stateGap
  have refusing : Refusing p H r u heap :=
    ⟨stage.saved.code, stack, stackTaken, stateGap, stage.fresh, site.texts.frozen stage.later,
      site.formats.frozen stage.later, stage.step.left room, stage.regs⟩
  refine from_there (refused host cover refusing f) fun w g fin done => ?_
  have ⟨w4, w0, df, code, later, step, rejected⟩ := done
  have saved := stage.saved.copied host later (step.copy (taken_part stackTaken
    (show Part (r 4 - 64#64, 72) _ by region))
    (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩))
  refine next w g fin ⟨saved, w4, w0, df, stage.later.trans later,
    stage.step.trans step (by simp) ?_⟩ (rejected.before stage.step)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inl ⟨_, .inl rfl, .refl⟩, .inl ⟨(r 4 - 16728#64, 16728), by simp, by region⟩⟩

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
