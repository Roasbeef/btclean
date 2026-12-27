import BtcLean.Impl.ISA.RV64.Chain.Active.ActiveTip
import BtcLean.Impl.ISA.X86.Chain.Active.PruneTips
import BtcLean.Impl.ISA.X86.Chain.Step.StepTest
import BtcLean.Impl.ISA.X86.Chain.UintCompare

/-!
  # The new tip in Core's chain activation on x86-64

  Checked claims:
  * `leads_stepTip`: if the block has connected, the program removes the candidates before the new
    tip. The loop ends if the new tip has more work than the old one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs e t x y b : Word}
  {a c d k l n cap bound : Nat} {r o u : Nat → Word} {g : Flags} {m heap : Memory} {V : ChainView}
  {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint}
  {post : State → Prop}

/-- What the program does with a failed block `e`. -/
abbrev FailNext (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (e : Word) (post : State → Prop) : Prop :=
  ∀ q g out S', StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S' q out →
    S'.stage = ⟨k, true⟩ → S'.mode = 1#64 → S'.code ≠ 5#64 →
      Advanced K bs fits V a n (some e) S'.view →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1208#64, q, g, out, fs⟩ post

/-- What the program does after it has connected the entry `n` of the branch. -/
private abbrev TipNext (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (d l : Nat) (post : State → Prop) : Prop :=
  ∀ q g out S', Climbing p lib H W K A fits fs r m k V R ts x y t bs a (n + 1) bound b cap xs S' q
    out → RoundRegs r b d l q out →
      Leads p lib ⟨coreAMD64ActivateStepBase + 1024#64, q, g, out, fs⟩ post

/-- The best candidate is still a candidate, and it does not come before the new tip. -/
private theorem tip_rest (path : StepPath (user p) K A m V bs a) (at_ : bs.path[n]? = some e)
    {X Y : ChainView} (advanced : Advanced K bs fits V a n none X) (alike : Alike K X Y) :
    ∃ i ∈ Y.tips.list, ¬K.tree.ranks.Less (Y.key i) e := by
  have mem : A.most ∈ Y.candidates := by
    rw [alike.candidates, advanced.tips]
    exact ⟨path.top, by simp, fun _ _ one => path.rises one⟩
  obtain ⟨i, mem, same⟩ := List.mem_map.mp mem
  exact ⟨i, mem, same ▸ path.rises at_⟩

/-- The function that removes candidates uses the first part of the stack of the callees. -/
private theorem pruned_top {S : Word × Nat} {T : Shape} (stack : Part (o 4 - 4168#64, 4176) S)
    (own : H.Owned m S.1 S.2) (h : Pruned p H S K V e o m T heap) :
    RV64.Chain.Pruned (user p) H S K V e (stackTop o) m T heap := by
  obtain ⟨here, ys, split, less, step⟩ := h
  have same : (stackTop o) 2 - 4176#64 = o 4 - 4168#64 := by
    change o 4 + 8#64 - 4176#64 = _
    bv_decide
  refine ⟨here, ys, split, less, step.parts fun q mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, .head _, by rw [same]; exact .head (by decide)⟩
  · exact ⟨q, .tail _ mem, .refl⟩

/-- The program removes the candidates before the new tip. -/
private theorem tip_prune (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (at_ : bs.path[n]? = some e)
    (frame : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S o heap)
    (stage : S.stage = ⟨k, true⟩) (valid : S.mode = 0#64 ∧ S.code = 0#64) {X : ChainView}
    (advanced : Advanced K bs fits V a n none X) (fit : fits X.active e)
    (active : S.view.active = X.active ++ [e]) (alike : Alike K X S.view)
    (call : CallRegs K r t u) (ret : readLE heap (r 4 - 400#64) 8 = 4308624#64)
    (regs : RoundRegs r b d l u heap) (u7 : u 7 = K.state)
    (next : TipNext p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs d l post) :
    Leads p lib ⟨coreAMD64PruneTipsBase, u, g, heap, fs⟩ post := by
  have ⟨u4, u5, u15, df⟩ := call
  have ⟨u3, u14, begin, aim⟩ := regs
  have stack := entry.stack
  have known := path.known e (List.mem_of_getElem? at_)
  have ⟨host, code, _⟩ := frame.here.saved
  have node := frame.here.run.node
  have low : Part (u 4 - 4168#64, 4176) (stepStack r) := by
    rw [u4]
    region
  refine leads_handed (leads_pruneTips (S := stepStack r) host code entry.cover (callee_link u4 ret)
    df (by rw [u4]; region) (by rw [u4]; region) low u7 node.chain (by rw [active]; simp) known
      (tip_rest path at_ advanced alike)) host.keep
        fun q g out q4 kept df' keeps ⟨T, pruned, rest⟩ same => ?_
  have low' : Part ((stackTop u) 2 - 4176#64, 4176) (stepStack r) := by
    change Part (u 4 + 8#64 - 4176#64, 4176) _
    rw [u4]
    region
  obtain ⟨node', moved⟩ := node.pruned low' (pruned_top low (node.owned _ (.head _)) pruned)
  have same' := callee_top (r := r) u4
  have step : NodeStep (user p) H W K 0 S.view S.rest [] (stackTop u) heap
      (fun _ _ _ _ _ _ => True) q out S.stage { S.view with tips := T } S.rest [] :=
    ⟨same'.symm ▸ node', by simp, same'.symm ▸ moved, trivial⟩
  obtain ⟨frame', copies⟩ := frame.quiet u4 step same (call.back q4 kept df')
  have slots : Copy heap out (r 4 - 392#64) (r 4 - 392#64) 144 := copies (slotPart r) (by simp)
  obtain ⟨_, before, split, less, _⟩ := pruned
  rw [u4, ret]
  exact next q g out _ ⟨frame', stage, valid, advanced.next at_ fit active alike split less rest
    fun pos d one => Or.inl (path.grows one at_ (by omega))⟩ ⟨by x_fact, by x_fact, by x_fact,
      by x_fact⟩

set_option maxRecDepth 65536 in
/-- The program compares the work of the new tip with the work of the old tip. -/
private theorem tip_compare (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (at_ : bs.path[n]? = some e) (old : t ∈ K.known)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a (n + 1) bound b cap xs S u
      heap) (regs : RoundRegs r b d l u heap)
    (more : ∀ q g out S', Climbing p lib H W K A fits fs r m k V R ts x y t bs a (n + 1) bound b cap
      xs S' q out → K.tree.ranks.work t < K.tree.ranks.work e →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1404#64, q, g, out, fs⟩ post)
    (next : ∀ q g out S', Climbing p lib H W K A fits fs r m k V R ts x y t bs a (n + 1) bound b cap
      xs S' q out → RoundRegs r b d l q out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1068#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1024#64, u, g, heap, fs⟩ post := by
  have ⟨host, _⟩ := state.here.saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u4, u5, u15, df⟩ := state.regs
  have ⟨u3, u14, begin, aim⟩ := regs
  have stack := entry.stack
  have chain := state.here.run.node.chain
  have known := path.known e (List.mem_of_getElem? at_)
  have fields : Shown (reads p) 8 (K.state + 72#64, 32) := chain.fields
  have first := chain.first
  have last : S.view.active.getLast? = some e := by
    rw [state.advanced.active, List.take_add_one, at_]
    simp
  obtain ⟨f, ending, some, shownTip, tipHere, tipGap⟩ := chain.tip last
  have shownTip : Shown (reads p) 8 (f - 8#64, 8) := shownTip
  have one := chain.entries e known
  have two := chain.entries t old
  have shown : Shown (reads p) 8 (t, 152) := two.shown
  have live : t ≠ 0#64 := host.live (by region)
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  x_run code' 1033 1404
  rw [ite_eq_right live]
  x_run code' 1047 1160
  rw [ite_eq_right some]
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
    readLE e (r 4 - 400#64) 8 = 4308660#64 ∧ readLE e (r 4 - 392#64) 8 = b ∧
      readLE e (r 4 - 320#64) 4 = BitVec.ofNat 64 d)
        ⟨by region, by x_fact, by x_fact, by x_fact⟩ fun e0 ⟨push, ret, begin, aim⟩ => ?_
  replace state := state.vary (q := u) stack (push.parts (List.forall_mem_singleton.mpr
    ⟨_, .head _, .refl⟩)) state.regs
  clear push first shownTip tipHere shown one two chain fields code'
  have chain := state.here.run.node.chain
  have one := (chain.entries e known).rank
  have two := (chain.entries t old).rank
  have low : Part (r 4 + 18446744073709551192#64, 24) (stepStack r) := by region
  have below := chain.below.2.2.2.2.2
  have used := used_part (state.here.run.node.owned _ (.head _)) low
  have gap {i : Word} (mem : i ∈ K.known) :
      Apart (r 4 + 18446744073709551192#64, 24) (i + 40#64, 32) :=
    ((below i mem).mono low).mono_right (by region)
  have first' := gap known
  have second' := gap old
  have shown' : Shown (reads p) 4 (e + 40#64, 104) := one.shown
  have shown'' : Shown (reads p) 4 (t + 40#64, 104) := two.shown
  have start : Frozen (user p) e0 e0 := fun _ _ => rfl
  x_call (leads_uintCompare) host state.here.saved.2.1.uint with q out changes q0
  rw [one.work, two.work] at q0
  have slot : Copy e0 out (r 4 - 392#64) (r 4 - 392#64) 76 := changes_copy changes
    (List.forall_mem_singleton.mpr (by region))
  replace state := state.called (q := q) (.changes changes (List.forall_mem_singleton.mpr used))
    ‹Frozen (user p) e0 out› (List.forall_mem_singleton.mpr low) ⟨by x_fact, by x_fact, by x_fact,
      by x_fact⟩
  rw [Nat.add_zero, Nat.add_zero] at state
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  x_run code' 1068 1404
  rw [q0]
  exact leads_branch (fun work => more _ _ out _ state ((sign_more_iff _ _).mp work)) fun _ =>
    next _ _ out _ state ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩

set_option maxRecDepth 65536 in
/-- If the block of the entry `e` has failed, the program goes on at the offset 1208. If the block
has connected, the program removes the candidates before the new tip. It leaves the loop if the new
tip has more work than the old one. -/
theorem leads_stepTip (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (at_ : bs.path[n]? = some e) (old : t ∈ K.known)
    (frame : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u heap)
    (stage : S.stage = ⟨k, true⟩) (tested : Tested K bs fits V a n e (resultWord (u 13)) S)
    (regs : RoundRegs r b d l u heap)
    (failed : FailNext p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs e post)
    (more : ∀ q g out S', Climbing p lib H W K A fits fs r m k V R ts x y t bs a (n + 1) bound b cap
      xs S' q out → K.tree.ranks.work t < K.tree.ranks.work e →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1404#64, q, g, out, fs⟩ post)
    (next : ∀ q g out S', Climbing p lib H W K A fits fs r m k V R ts x y t bs a (n + 1) bound b cap
      xs S' q out → RoundRegs r b d l q out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1068#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1007#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := frame.here.saved.1
  have ⟨u4, u5, u15, df⟩ := frame.regs
  have ⟨u3, u14, begin, aim⟩ := regs
  have stack := entry.stack
  have code' := (entry.act.frozen frame.here.run.later) .activateStep
  x_run code' 1016 1208
  rcases tested with ⟨some, valid, X, advanced, fit, active, alike⟩ | ⟨none, one, two, advanced⟩
  · rw [ite_eq_right (mt result_zero.mpr some)]
    x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
      readLE e (r 4 - 400#64) 8 = 4308624#64 ∧ readLE e (r 4 - 392#64) 8 = b ∧
        readLE e (r 4 - 320#64) 4 = BitVec.ofNat 64 d)
          ⟨by region, by x_fact, by x_fact, by x_fact⟩ fun e0 ⟨push, ret, begin, aim⟩ => ?_
    exact tip_prune entry path at_ (frame.vary stack (push.parts (List.forall_mem_singleton.mpr
      ⟨_, .head _, .refl⟩)) frame.regs) stage valid advanced fit active alike ⟨by x_fact, by x_fact,
        by x_fact, by x_fact⟩ ret ⟨by x_fact, by x_fact, begin, aim⟩ (by x_fact)
          fun q g out S' state regs => tip_compare entry path at_ old state regs more next
  · rw [ite_eq_left (result_zero.mp none)]
    exact failed _ _ heap S frame stage one two advanced

end BtcLean.Impl.ISA.X86.Chain
