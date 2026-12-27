import BtcLean.Impl.ISA.RV64.Chain.MostWork.MarkPath
import BtcLean.Impl.ISA.RV64.Chain.MostWork.WalkDown
import BtcLean.Impl.ISA.RV64.Chain.UintCompare

/-!
  # A candidate above a failed block in Core on RV64

  Checked claims:
  * `leads_failTip`: the program removes the candidate, the entries down to the failed block and
    the failed block from the set of candidates.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell e f z : Word}
  {K : ChainPlace} {V V' : ChainView} {r u : Nat → Word} {m heap : Memory} {c : Nat}

/-- The registers that the program keeps. -/
local notation "calm" => [2, 3, 4, 9, 18, 19, 20, 26]

/-- The state after the removal of the candidate `e`. -/
def FailedTip (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (K : ChainPlace) (V : ChainView) (r : Nat → Word) (m : Memory) (V' : ChainView) (e : Word)
    (u v : Nat → Word) (fin : Memory) : Prop :=
  ∃ W c, Selecting p lib H cell K V r m W c fin ∧ W.tips.list.Sublist V'.tips.list ∧
    (∀ y ∈ W.tips.list, V.key y ≠ e) ∧ Keeps calm v u

/-- The entries on the path to a failed block are the ones to mark. -/
theorem condemned (narrowed : Narrowed K V V') (known : KnownBlocks K.tree K.known)
    (path : Above K.tree (OnPath K V' z) z e) (bad : ¬Usable K.tree V.active V.status z) :
    Above K.tree (Condemned K V V' z) z e := by
  induction path with
  | here => exact .here
  | step one rest ih =>
    refine .step ⟨one.1, one.2.1, one.2.2.2, ?_⟩ ih
    exact (Above.step one rest).unusable bad fun x good =>
      ⟨known.nonzero x good.1, narrowed.active ▸ good.2.2.1⟩

set_option maxRecDepth 65536 in
/-- The program removes the candidate `e` in S6. The failed block is `z` in S0. -/
theorem leads_failTip (cover : TipCover p lib H)
    (stack : Owned p.readable p.writable 16 (selectStack r))
    (room : ∃ k, H.room m (k + unmarked K V)) (known : KnownBlocks K.tree K.known)
    (state : Selecting p lib H cell K V r m V' c heap) (mem : e ∈ K.known) (last : z ∈ K.known)
    (path : Above K.tree (OnPath K V' z) z e) (off : ¬K.tree.Joined V'.active z)
    (flag : V'.status z &&& 96#64 ≠ 0#64) (value : readLE heap (r 2 - 168#64) 8 = e)
    (moved : u 12 = 0#64 ∧ z = e ∨ u 12 = 1#64 ∧ u 24 = z) (u2 : u 2 = r 2 - 208#64)
    (u8 : u 8 = z) (u9 : u 9 = r 2 - 160#64) (u18 : u 18 = K.state + 152#64)
    (u20 : u 20 = r 2 - 168#64) (u22 : u 22 = e) (u25 : u 25 = f) (failed : f ≠ 0#64)
    (u26 : u 26 = K.state) :
    Leads p lib ⟨coreRV64FindMostWorkBase + 210#64, u, heap⟩
      (Reached (coreRV64FindMostWorkBase + 264#64)
        (FailedTip p lib H cell K V r m V' e u)) := by
  have bad : ¬Usable K.tree V.active V.status z := by
    rw [← state.narrowed.usable]
    exact fun good => flag (good.sound (known.nonzero z last) off).1.1
  have marks := condemned state.narrowed known path bad
  have worse : ¬Usable K.tree V.active V.status e := by
    cases marks with
    | here => exact bad
    | step one _ => exact one.2.2.2
  -- The mark loop and the last removal.
  have finish (v : Nat → Word) (e1 : Memory) (V1 : ChainView) (c1 : Nat)
      (state1 : Selecting p lib H cell K V r m V1 c1 e1) (same : V1.tips = V'.tips)
      (status : V1.status = V'.status) (one : readLE e1 (r 2 - 160#64) 8 = e)
      (two : readLE e1 (r 2 - 168#64) 8 = z) (v2 : v 2 = r 2 - 208#64) (v8 : v 8 = z)
      (v9 : v 9 = r 2 - 160#64) (v18 : v 18 = K.state + 152#64) (v20 : v 20 = r 2 - 168#64)
      (v22 : v 22 = e) (v25 : v 25 = f) (v26 : v 26 = K.state) (kept : Keeps calm v u) :
      Leads p lib ⟨if e = z then coreRV64FindMostWorkBase + 256#64
          else coreRV64FindMostWorkBase + 346#64, v, e1⟩
        (Reached (coreRV64FindMostWorkBase + 264#64)
          (FailedTip p lib H cell K V r m V' e u)) := by
    refine (leads_markPath (H := H) cover stack room known last (marks.imp fun x => by
      rw [Condemned, Condemned, status]
      exact id) state1 one v2 v8 v9 v18 v22 v25 failed v26).bind ?_
    rintro ⟨_, w, e2⟩ ⟨rfl, W, c2, state2, sub, gone, kept2, slot2⟩
    dsimp only at state2 sub gone kept2 slot2 ⊢
    replace kept2 : Keeps [2, 3, 4, 8, 9, 18, 19, 20, 26] w v := kept2
    have ⟨host, code, _⟩ := state2.saved
    have code' := code.chain .findMostWork
    have slot : Shown p.readable 8 (r 2 - 168#64, 8) := by region
    rv_run code'
    refine (leads_dropTip (H := H) (back := coreRV64FindMostWorkBase + 264#64) cover stack
      state2 last bad rfl (by decide) (by rv_fact) (by rv_fact) (by rv_fact) slot (by region)
      (slot2.trans two)).mono ?_
    rintro ⟨_, y, fin⟩ ⟨rfl, T, none, dropped, state3, kept3, _⟩
    dsimp only at state3 kept3 ⊢
    replace kept3 : Keeps [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] y _ := kept3
    refine ⟨rfl, _, c2, state3, dropped.sub.trans (same ▸ sub), fun x inside => ?_, by
      dsimp only; rv_keeps⟩
    have ⟨inside, other⟩ := (dropped.mem x).mp inside
    by_cases top : e = z
    · rw [← state2.narrowed.key, top]
      exact other
    · exact gone top x inside
  -- The program starts the mark loop at the candidate.
  have front {pc : Word} (v : Nat → Word) (e1 : Memory) (V1 : ChainView)
      (state1 : Selecting p lib H cell K V r m V1 c e1) (same : V1.tips = V'.tips)
      (status : V1.status = V'.status) (two : readLE e1 (r 2 - 168#64) 8 = z)
      (v2 : v 2 = r 2 - 208#64) (v8 : v 8 = z)
      (v9 : v 9 = r 2 - 160#64) (v18 : v 18 = K.state + 152#64)
      (v20 : v 20 = r 2 - 168#64) (v22 : v 22 = e) (v25 : v 25 = f) (v26 : v 26 = K.state)
      (kept : Keeps calm v u)
      (at_ : pc = coreRV64FindMostWorkBase + 250#64 ∨ pc = coreRV64FindMostWorkBase + 340#64) :
      Leads p lib ⟨pc, v, e1⟩ (Reached (coreRV64FindMostWorkBase + 264#64)
        (FailedTip p lib H cell K V r m V' e u)) := by
    have ⟨host, code, _⟩ := state1.saved
    have start : Later p e1 e1 := .refl
    have code' := code.chain .findMostWork
    rcases at_ with rfl | rfl
    all_goals
      rv_run code' 256 346
      refine leads_pause (known := fun e2 => Changes [(r 2 - 160#64, 8)] e1 e2 ∧
        readLE e2 (r 2 - 160#64) 8 = e ∧ Later p e1 e2) ⟨by region, by rv_fact, by assumption⟩ ?_
      rintro e2 ⟨stores, value2, after⟩
      exact finish _ _ _ _ (state1.quiet stores (List.forall_mem_singleton.mpr (by region)) after)
        same status value2 (by rv_fact) v2 v8 v9 v18 v20 v22 v25 v26 kept
  -- The program stores the best failed entry.
  have store (v : Nat → Word) (e1 : Memory) (state1 : Selecting p lib H cell K V r m V' c e1)
      (two : readLE e1 (r 2 - 168#64) 8 = z) (v2 : v 2 = r 2 - 208#64) (v8 : v 8 = z)
      (v9 : v 9 = r 2 - 160#64) (v15 : v 15 = K.chainman) (v18 : v 18 = K.state + 152#64)
      (v20 : v 20 = r 2 - 168#64) (v22 : v 22 = e) (v25 : v 25 = f) (v26 : v 26 = K.state)
      (kept : Keeps calm v u) :
      Leads p lib ⟨coreRV64FindMostWorkBase + 246#64, v, e1⟩
        (Reached (coreRV64FindMostWorkBase + 264#64)
          (FailedTip p lib H cell K V r m V' e u)) := by
    have ⟨host, code, _⟩ := state1.saved
    have slot := state1.here.slot
    have clear := state1.here.below.2.2.1
    have start : Later p e1 e1 := .refl
    have code' := code.chain .findMostWork
    rv_run code' 246 250
    refine leads_pause (known := fun e2 => Changes [(K.chainman + 24#64, 8)] e1 e2 ∧
      readLE e2 (K.chainman + 24#64) 8 = e ∧ Later p e1 e2)
      ⟨by region, by rv_fact, by assumption⟩ ?_
    rintro e2 ⟨stores, value2, same⟩
    have state2 := state1.blamed stores same value2 mem worse
    exact front _ _ _ state2 rfl rfl (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) (.inl rfl)
  -- The program compares the work.
  have look (v : Nat → Word) (e1 : Memory) (state1 : Selecting p lib H cell K V r m V' c e1)
      (two : readLE e1 (r 2 - 168#64) 8 = z) (v2 : v 2 = r 2 - 208#64) (v8 : v 8 = z)
      (v9 : v 9 = r 2 - 160#64) (v18 : v 18 = K.state + 152#64) (v20 : v 20 = r 2 - 168#64)
      (v22 : v 22 = e) (v25 : v 25 = f) (v26 : v 26 = K.state) (kept : Keeps calm v u) :
      Leads p lib ⟨coreRV64FindMostWorkBase + 214#64, v, e1⟩
        (Reached (coreRV64FindMostWorkBase + 264#64)
          (FailedTip p lib H cell K V r m V' e u)) := by
    have ⟨host, code, _⟩ := state1.saved
    have fields := state1.here.fields
    have chainman := state1.here.chainman
    have slot := state1.here.slot
    have worst := state1.here.worst
    have code' := code.chain .findMostWork
    rv_run code' 246
    refine leads_branch (fun none => ?_) fun some => ?_
    · exact store _ _ state1 two (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    obtain ⟨second, away⟩ := state1.here.worstAt some
    have low : Part (r 2 - 208#64 - 32#64, 32) (selectStack r) := by region
    have keep := host.keep
    replace away := away.mono low
    have shown := (state1.here.entries e mem).shown
    have clear := state1.here.below.2.2.2.2.2 e mem
    rv_run code'
    have after : Later p e1 e1 := .refl
    rv_call (leads_uintCompare (cell := cell)) host code.uint with q e2 changes result
    have quiet : ∀ s ∈ [(r 2 - 208#64 - 32#64, 32)], Part s (r 2 - 4496#64, 4376) :=
      List.forall_mem_singleton.mpr (by region)
    have state2 := state1.quiet changes quiet after
    have chainman2 := state2.here.chainman
    have code' := code.chain .findMostWork
    rv_run code' 246 340
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · exact front _ _ _ state2 rfl rfl (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps) (.inr rfl)
    · rv_run code' 246
      exact store _ _ state2 (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
  have ⟨host, code, _⟩ := state.saved
  have code' := code.chain .findMostWork
  have start : Later p heap heap := .refl
  rcases moved with ⟨u12, rfl⟩ | ⟨u12, u24⟩
  · rv_run code' 214
    exact look _ _ state value u2 u8 u9 u18 u20 u22 u25 u26 (by rv_keeps)
  · rv_run code' 214
    rv_run code' 214
    refine leads_pause (known := fun e2 => Changes [(r 2 - 168#64, 8)] heap e2 ∧
      readLE e2 (r 2 - 168#64) 8 = z ∧ Later p heap e2) ⟨by region, by rv_fact, by assumption⟩ ?_
    rintro e2 ⟨stores, value2, after⟩
    exact look _ _ (state.quiet stores (List.forall_mem_singleton.mpr (by region)) after) value2
      u2 u8 u9 u18 u20 u22 u25 u26 (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
