import BtcLean.Impl.ISA.RV64.Chain.Active.ActiveTip
import BtcLean.Impl.ISA.RV64.Chain.Active.PruneTips
import BtcLean.Impl.ISA.RV64.Chain.Step.StepTest
import BtcLean.Impl.ISA.RV64.Chain.UintCompare

/-!
  # The new tip in Core's chain activation on RV64

  Checked claims:
  * `leads_stepTip`: if the block has connected, the program removes the candidates before the new
    tip. The loop ends if the new tip has more work than the old one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell e t v w x y b z : Word}
  {a c g j k l n cap bound total : Nat} {r u : Nat → Word} {m heap : Memory} {V : ChainView}
  {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint}
  {post : State → Prop}

/-- What the program does with a failed block `e`. -/
abbrev FailNext (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (cell : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (e : Word) (post : State → Prop) : Prop :=
  ∀ q out S', StepFrame p lib H W K A cell r m V R ts x y t bound b cap xs S' q out →
    S'.stage = ⟨k, true⟩ → S'.mode = 1#64 → S'.code ≠ 5#64 →
      Advanced K bs fits V a n (some e) S'.view →
        Leads p lib ⟨coreRV64ActivateStepBase + 700#64, q, out⟩ post

/-- What the program does after it has connected the entry `n` of the branch. -/
private abbrev TipNext (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (cell : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (z : Word) (g l : Nat) (post : State → Prop) : Prop :=
  ∀ q out S', Climbing p lib H W K A fits cell r m k V R ts x y t bs a (n + 1) bound b cap xs S' q
    out → RoundRegs r b z g l q out → Leads p lib ⟨coreRV64ActivateStepBase + 602#64, q, out⟩ post

/-- The best candidate is still a candidate, and it does not come before the new tip. -/
private theorem tip_rest (path : StepPath p K A m V bs a) (at_ : bs.path[n]? = some e)
    {X Y : ChainView} (advanced : Advanced K bs fits V a n none X) (alike : Alike K X Y) :
    ∃ i ∈ Y.tips.list, ¬K.tree.ranks.Less (Y.key i) e := by
  have mem : A.most ∈ Y.candidates := by
    rw [alike.candidates, advanced.tips]
    exact ⟨path.top, by simp, fun _ _ one => path.rises one⟩
  obtain ⟨i, mem, same⟩ := List.mem_map.mp mem
  exact ⟨i, mem, same ▸ path.rises at_⟩

/-- The program removes the candidates before the new tip. -/
private theorem tip_prune (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (at_ : bs.path[n]? = some e)
    (frame : StepFrame p lib H W K A cell r m V R ts x y t bound b cap xs S u heap)
    (stage : S.stage = ⟨k, true⟩) (valid : S.mode = 0#64 ∧ S.code = 0#64) {X : ChainView}
    (advanced : Advanced K bs fits V a n none X) (fit : fits X.active e)
    (active : S.view.active = X.active ++ [e]) (alike : Alike K X S.view)
    (regs : RoundRegs r b z g l u heap) (u1 : u 1 = coreRV64ActivateStepBase + 602#64)
    (u10 : u 10 = K.state)
    (next : TipNext p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs z g l post) :
    Leads p lib ⟨coreRV64PruneTipsBase, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := frame.regs
  have ⟨u8, u20, u26, u27, aim⟩ := regs
  have stack := entry.stack
  have known := path.known e (List.mem_of_getElem? at_)
  have ⟨host, code, _⟩ := frame.here.saved
  have node := frame.here.run.node
  have low : Part (u 2 - 4176#64, 4176) (stepStack r) := by
    rw [u2]
    region
  refine leads_handed (leads_pruneTips (S := stepStack r) host code entry.cover (by rw [u1]; decide)
    (by rw [u2]; region) low u10 node.chain (by rw [active]; simp) known
      (tip_rest path at_ advanced alike)) host.keep
        fun q out q2 saves keeps ⟨T, pruned, rest⟩ same => ?_
  obtain ⟨node', moved⟩ := node.pruned low pruned
  have same' := callee_stack u2
  have step : NodeStep p H W K 0 1048576 S.view S.rest [] u heap (fun _ _ _ _ _ _ => True) q out
      S.stage { S.view with tips := T } S.rest [] :=
    ⟨same'.symm ▸ node', by simp, same'.symm ▸ moved, trivial⟩
  obtain ⟨frame', copies⟩ := frame.quiet (q' := q) u2 step same ⟨q2.trans u2, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  have slots : Copy heap out (r 2 - 432#64) (r 2 - 432#64) 128 := copies (slotPart r) (by simp)
  obtain ⟨_, before, split, less, _⟩ := pruned
  rw [u1]
  exact next q out _ ⟨frame', stage, valid, advanced.next at_ fit active alike split less rest
    fun pos d one => Or.inl (path.grows one at_ (by omega))⟩ ⟨by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact⟩

private theorem tip_place (a e : Word) :
    a + (e - a + 18446744073709551608#64) = e - 8#64 := by bv_decide

set_option maxRecDepth 65536 in
/-- The program compares the work of the new tip with the work of the old tip. -/
private theorem tip_compare (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (at_ : bs.path[n]? = some e) (old : t ∈ K.known)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a (n + 1) bound b cap xs S u
      heap) (regs : RoundRegs r b z g l u heap)
    (more : ∀ q out S', Climbing p lib H W K A fits cell r m k V R ts x y t bs a (n + 1) bound b cap
      xs S' q out → K.tree.ranks.work t < K.tree.ranks.work e →
        Leads p lib ⟨coreRV64ActivateStepBase + 810#64, q, out⟩ post)
    (next : ∀ q out S', Climbing p lib H W K A fits cell r m k V R ts x y t bs a (n + 1) bound b cap
      xs S' q out → RoundRegs r b z g l q out →
        Leads p lib ⟨coreRV64ActivateStepBase + 642#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 602#64, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨u8, u20, u26, u27, aim⟩ := regs
  have stack := entry.stack
  have ⟨host, code, _⟩ := state.here.saved
  have keep := host.keep
  have chain := state.here.run.node.chain
  have known := path.known e (List.mem_of_getElem? at_)
  have fields := chain.fields
  have first := chain.first
  have ⟨_, spot⟩ := state.fixed
  have last : S.view.active.getLast? = some e := by
    rw [state.advanced.active, List.take_add_one, at_]
    simp
  obtain ⟨f, ending, some, shownTip, tipHere, tipGap⟩ := chain.tip last
  rw [← tip_place S.view.array f] at shownTip tipHere
  have one := chain.entries e known
  have two := chain.entries t old
  have shown := two.shown
  have live : t ≠ 0#64 := host.live (by region)
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have start : Later p heap heap := .refl
  rv_run code' 926 810
  rw [ite_eq_right live]
  rv_run code' 926
  rw [ite_eq_right some]
  rv_run code'
  have low : Part (r 2 - 464#64, 32) (stepStack r) := by region
  have below := chain.below.2.2.2.2.2
  have used := used_part (state.here.run.node.owned _ (.head _)) low
  have gap {i : Word} (mem : i ∈ K.known) : Apart (r 2 - 464#64, 32) (i + 40#64, 32) :=
    ((below i mem).mono low).mono_right (by region)
  have first' := gap known
  have second' := gap old
  have shown' := one.rank.shown
  have shown'' := two.rank.shown
  rv_call (leads_uintCompare (cell := cell) (code := code.uint)) with q out changes q10
  rw [one.rank.work, two.rank.work] at q10
  have step : Changes [(r 2 - 464#64, 32)] heap out := by region
  have slot : Copy heap out (r 2 - 416#64) (r 2 - 416#64) 8 := changes_copy step
    (List.forall_mem_singleton.mpr (by region))
  replace state := state.called (q := q) (.changes step (List.forall_mem_singleton.mpr used)) start
    (List.forall_mem_singleton.mpr low) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_keeps⟩
  rw [Nat.add_zero, Nat.add_zero] at state
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  rv_run code' 642 810
  refine leads_branch (fun work => more q out S state ((order_more_iff _ _).mp work)) fun _ =>
    next q out S state ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- If the block of the entry `e` has failed, the program goes on at the offset 700. If the block
has connected, the program removes the candidates before the new tip. It leaves the loop if the new
tip has more work than the old one. -/
theorem leads_stepTip (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (at_ : bs.path[n]? = some e) (old : t ∈ K.known)
    (frame : StepFrame p lib H W K A cell r m V R ts x y t bound b cap xs S u heap)
    (stage : S.stage = ⟨k, true⟩) (tested : Tested K bs fits V a n e (u 18) S)
    (regs : RoundRegs r b z g l u heap)
    (failed : FailNext p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs e post)
    (more : ∀ q out S', Climbing p lib H W K A fits cell r m k V R ts x y t bs a (n + 1) bound b cap
      xs S' q out → K.tree.ranks.work t < K.tree.ranks.work e →
        Leads p lib ⟨coreRV64ActivateStepBase + 810#64, q, out⟩ post)
    (next : ∀ q out S', Climbing p lib H W K A fits cell r m k V R ts x y t bs a (n + 1) bound b cap
      xs S' q out → RoundRegs r b z g l q out →
        Leads p lib ⟨coreRV64ActivateStepBase + 642#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 592#64, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := frame.regs
  have ⟨u8, u20, u26, u27, aim⟩ := regs
  have stack := entry.stack
  have ⟨host, _⟩ := frame.here.saved
  have code' := (entry.act.frozen frame.here.run.later) .activateStep
  rv_run code' 700
  rcases tested with ⟨some, valid, X, advanced, fit, active, alike⟩ | ⟨none, one, two, advanced⟩
  · rw [ite_eq_right some]
    rv_run code'
    exact tip_prune entry path at_ { frame with regs := ⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ } stage valid advanced fit active
        alike ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, aim⟩ (by rv_fact; rfl) (by rv_fact)
          fun q out S' state regs => tip_compare entry path at_ old state regs more next
  · rw [ite_eq_left none]
    exact failed u heap S frame stage one two advanced

end BtcLean.Impl.ISA.RV64.Chain
