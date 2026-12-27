import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Refused
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Reject

/-!
  # The end of the rejections of ContextualCheckBlock of Core on x86-64

  Each rejection returns the two strings and comes to the common end with the result false.

  Checked claims:
  * `refused`: each rejection records the code `BLOCK_CONSENSUS` in the state and comes to the
    common end.
  * `Stage.refuse`: a rejection, seen from the start of the function.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch Later RejectedState Text below taken_part)
open BtcLean.Impl.ISA.RV64.Chain.ContextBlock (Fault)
open CheckWitness (WitnessCover)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a n o v : Word}
  {m mid heap : Memory} {r u : Nat → Word} {g : Flags} {f : Fault} {b : BtcLean.Block}
  {P : ChainParams} {rest : Branch} {c : Nat} {post : State → Prop}

/-- The store of the return address by a call. -/
private theorem slot {v : Word} : Changes [(r 4 + 18446744073709550808#64 - 8#64, 8)] m
    (storeLE 8 m (r 4 + 18446744073709550800#64) v) := by region

/-- The end of a rejection. -/
private theorem complete {w : Nat → Word} (told : Told p H r m 4 [] w mid) (w0 : w 0 = 0#64) :
    Refused p H 4 r m w mid := by
  obtain ⟨w4, df, code, later, now⟩ := told
  exact ⟨w4, w0, df, code, later, now.finish.1, now.finish.2.1⟩

section
variable (host : Host p lib fs) (cover : WitnessCover p lib H)
  (desk : RV64.Chain.Desk (user p) H (lower r) (r 4 - 808#64) (r 6) (r 4 - 440#64) (r 4 - 584#64) m)

set_option hygiene false in
/-- The string `y` goes back with a call. -/
local macro "drop_reason " : tactic => `(tactic|
  (have ⟨_, _, _, _, _, _, texts⟩ := now.1
   have code' := code .contextualCheckBlock
   x_run code'
   x_heap (leads_dropText (sp := r 4 + 18446744073709550808#64) host code cover.heaps
     (w4 := by x_fact) (push := slot) (h := texts) (x := y) (mem := by simp) (x1 := y1)
     (stack := stack) (stackTaken := desk.stackTaken) (own := desk.two) (gap := desk.twoGap))
     with q out same keeps step))

set_option hygiene false in
/-- The string `x` goes back with a call. -/
local macro "drop_message " : tactic => `(tactic|
  (have ⟨_, _, _, _, _, _, texts⟩ := now.1
   have code' := code .contextualCheckBlock
   x_run code'
   x_heap (leads_dropText (sp := r 4 + 18446744073709550808#64) host code cover.heaps
     (w4 := by x_fact) (push := slot) (h := texts) (x := x) (mem := by simp) (x1 := x1)
     (stack := stack) (stackTaken := desk.stackTaken) (own := desk.one) (gap := desk.oneGap))
     with q fin same keeps step))

include host cover desk

set_option maxRecDepth 65536 in
/-- The strings of a transaction that is not final. -/
private theorem dropped_nonfinal (both : Both p H v r m u mid) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 377#64, u, g, mid, fs⟩
      (Reached (coreAMD64ContextualCheckBlockBase + 395#64) fs (Refused p H 4 r m)) := by
  obtain ⟨x, y, x1, y1, u3, u14, u13, u4, df, code, later, now⟩ := both
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  simp only [subLiteral] at desk x1 y1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709550808#64 - 4272#64, 4272) :=
    desk.stack
  drop_reason
  replace now := now.pop (us := []) (vs := [x]) desk step (by simpa [x1] using desk.oneGap)
  drop_message
  replace now := now.pop (us := []) (vs := []) desk step (by simp)
  have code' := code .contextualCheckBlock
  x_run code' 395
  exact reached (complete ⟨by x_fact, by x_fact, by assumption, by assumption, now⟩
    (by x_fact))

set_option maxRecDepth 65536 in
/-- The strings of a wrong height. The script for the height has no block. -/
private theorem dropped_height (few : n ≤ 28#64) (both : Both p H n r m u mid) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1850#64, u, g, mid, fs⟩
      (Reached (coreAMD64ContextualCheckBlockBase + 395#64) fs (Refused p H 4 r m)) := by
  obtain ⟨x, y, x1, y1, u3, u14, u13, u4, df, code, later, now⟩ := both
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  simp only [subLiteral] at desk x1 y1
  have stack : Owned (reads p) (writes p) 16 (r 4 + 18446744073709550808#64 - 4272#64, 4272) :=
    desk.stack
  drop_reason
  replace now := now.pop (us := []) (vs := [x]) desk step (by simpa [x1] using desk.oneGap)
  drop_message
  replace now := now.pop (us := []) (vs := []) desk step (by simp)
  have code' := code .contextualCheckBlock
  x_run code' 395
  refine leads_branch (fun _ => ?_) fun more => ?_
  · x_run code' 395
    exact reached (complete ⟨by x_fact, by x_fact, by assumption, by assumption, now⟩
      (by x_fact))
  · exfalso
    clear * - more few
    bv_omega

end

/-- Each rejection comes to the common end. -/
theorem refused (host : Host p lib fs) (cover : WitnessCover p lib H) (h : Refusing p H r u m)
    (at_ : Refusal f o) (few : f = .height → u 13 ≤ 28#64 ∧ u 14 = r 4 - 440#64) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + o, u, g, m, fs⟩
      (Reached (coreAMD64ContextualCheckBlockBase + 395#64) fs (Refused p H 4 r m)) := by
  have desk := h.places
  cases at_
  case nonfinal =>
    exact from_there (recorded_nonfinal host cover h) fun w g out both =>
      dropped_nonfinal host cover desk both
  case differs =>
    exact from_there (recorded_differs host cover h (few rfl).2) fun w g out both =>
      dropped_height host cover desk (few rfl).1 both
  case short =>
    exact from_there (recorded_short host cover h (few rfl).2) fun w g out both =>
      dropped_height host cover desk (few rfl).1 both

/-- A rejection. -/
theorem Stage.refuse (site : Site p H P a rest b r m) (host : Host p lib fs)
    (cover : WitnessCover p lib H) (stage : Stage p H fs n c r m u heap) (at_ : Refusal f o)
    (few : f = .height → u 13 ≤ 28#64 ∧ u 14 = r 4 - 440#64)
    (room : ∃ k, H.room m (k + (c + 4)))
    (next : ∀ u g heap, Halted p H fs (c + 4) 0#64 r m u heap →
      RejectedState (user p) H (r 6) 1#64 m heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 395#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + o, u, g, heap, fs⟩ post := by
  have stack := site.stack
  have stackTaken := stage.step.owned site.stackTaken
  have stateGap := site.stateGap
  have regs := stage.regs
  have refusing : Refusing p H r u heap :=
    ⟨stage.saved.code, stack, stackTaken, stateGap, stage.fresh, site.finality.frozen stage.later,
      site.height.frozen stage.later, site.body.frozen stage.later, stage.step.left room,
      regs.u4, regs.u5, regs.df⟩
  refine from_there (refused host cover refusing at_ few) fun w g fin done => ?_
  have ⟨w4, w0, df, code, later, step, rejected⟩ := done
  have saved := stage.saved.copied host later (step.copy (taken_part stackTaken
    (show Part (r 4 - 64#64, 72) _ by region))
    (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩))
  refine next w g fin ⟨saved, w4, w0, df, stage.later.trans later,
    stage.step.trans step (by simp) ?_⟩ (rejected.before stage.step)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inl ⟨_, .inl rfl, .refl⟩, .inl ⟨(r 4 - 17544#64, 17544), by simp, by region⟩⟩

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
