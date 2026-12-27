import BtcLean.Impl.ISA.RV64.Chain.MostWork.Rounds

/-!
  # The choice of the best chain in Core on RV64

  Checked claims:
  * `leads_findMostWork`: `Chainstate::FindMostWorkChain` returns the candidate that the rule for
    the best chain prefers, or null if the node cannot follow any candidate. It removes only
    candidates that the node cannot follow, and it marks only entries of this kind.

  The theorem is for a node that has stored all blocks of the candidates. The program has another
  path for a candidate whose blocks are missing.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word} {K : ChainPlace}
  {V : ChainView} {r u : Nat → Word} {m heap : Memory}

/-- What the function may change: its stack, the best failed entry, the two sets, the status of
the entries, and the nodes that it returns to the allocator. -/
abbrev mostWorkParts (K : ChainPlace) (V : ChainView) (r : Nat → Word) : List (Word × Nat) :=
  tipBlocks V ++ movingParts (selectStack r) K V

/-- The memory after the function, which has returned `x`. -/
def MostWork (p : Permissions) (H : Heap (Data p)) (K : ChainPlace) (V : ChainView)
    (r : Nat → Word) (m : Memory) (x : Word) (fin : Memory) : Prop :=
  Chosen K V x ∧ ∃ W c, SelectionAt p H (selectStack r) K W fin ∧ Narrowed K V W ∧
    Selected K V W x ∧ Since H (tipBlocks V) (movingParts (selectStack r) K V) c m fin ∧
      c + unmarked K W = unmarked K V

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem most_exit (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (selectStack r))
    (done : RoundsEnd p lib H cell K V r m u heap) :
    Leads p lib ⟨coreRV64FindMostWorkBase + 274#64, u, heap⟩
      (Handed H ⟨coreRV64FindMostWorkBase, r, m⟩ (mostWorkParts K V r) fun v fin =>
        MostWork p H K V r m (v 10) fin) := by
  obtain ⟨W, c, state, ⟨u2, u9, u18, u19, u20, u26, kept⟩, selected⟩ := done
  have ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ :=
    state.saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .findMostWork
  rv_run code'
  rv_run code'
  exact handed_back link rfl (by rv_fact) (by rv_keeps) state.trail.keeps
    ⟨selected.chosen state.narrowed state.here.sorted, W, c, state.here, state.narrowed, selected,
      state.trail, state.cost⟩

set_option maxRecDepth 65536 in
/-- `FindMostWorkChain` returns the best candidate of the `Chainstate` at A0. -/
theorem leads_findMostWork (host : Host p lib cell m) (code : ChainCode p m)
    (cover : TipCover p lib H) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (selectStack r)) (place : r 10 = K.state)
    (here : SelectionAt p H (selectStack r) K V m) (known : KnownBlocks K.tree K.known)
    (stored : ∀ e ∈ K.known, V.status e &&& 8#64 ≠ 0#64)
    (room : ∃ k, H.room m (k + unmarked K V)) :
    Leads p lib ⟨coreRV64FindMostWorkBase, r, m⟩
      (Handed H ⟨coreRV64FindMostWorkBase, r, m⟩ (mostWorkParts K V r) fun v fin =>
        MostWork p H K V r m (v 10) fin) := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have own := here.tips.object
  have first := here.tips.tree.first
  have code' := code.chain .findMostWork
  have start : Later p m m := .refl
  have clear := here.below.2.2.2.1 _ (.head _)
  rv_run code' 66
  refine leads_pause (known := fun e => Changes [(r 2 - 192#64, 192)] m e ∧
    SelectSaved p lib cell r e ∧ Later p m e) ⟨by region, ?_, by assumption⟩ ?_
  · refine ⟨by assumption, by assumption, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro e ⟨stores, saved, same⟩
  have part : Part (r 2 - 192#64, 192) (selectStack r) := by region
  have since : Since H [] [(r 2 - 192#64, 192)] 0 m e := .changes stores
    (List.forall_mem_singleton.mpr (used_part (here.used (selectStack r) (.head _)) part))
  have state : Selecting p lib H cell K V r m V 0 e := {
    saved := saved
    same := same
    here := here.quiet since (List.forall_mem_singleton.mpr part)
    narrowed := .refl
    trail := (since.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)).more (by simp)
    anew := fun y mem => .inl mem
    cost := Nat.zero_add _
    stored := stored }
  have ⟨host, code, _⟩ := saved
  have code' := code.chain .findMostWork
  rv_run code' 70 272
  refine (leads_rounds (H := H) cover stack room known state ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩).bind ?_
  rintro ⟨_, v, fin⟩ ⟨rfl, done⟩
  exact most_exit link stack done

end BtcLean.Impl.ISA.RV64.Chain
