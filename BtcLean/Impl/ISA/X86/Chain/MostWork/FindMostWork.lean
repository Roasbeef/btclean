import BtcLean.Impl.ISA.RV64.Chain.MostWork.FindMostWork
import BtcLean.Impl.ISA.X86.Chain.MostWork.Rounds

/-!
  # The choice of the best chain in Core on x86-64

  Checked claims:
  * `leads_findMostWork`: `Chainstate::FindMostWorkChain` returns the candidate that the rule for
    the best chain prefers, or null if the node cannot follow any candidate. It removes only
    candidates that the node cannot follow, and it marks only entries of this kind.

  The theorem is for a node that has stored all blocks of the candidates. The program has another
  path for a candidate whose blocks are missing.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ChainPlace ChainView Chosen KnownBlocks Narrowed Selected
  SelectionAt Since changes_frozen movingParts tipBlocks unmarked used_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {K : ChainPlace}
  {V : ChainView} {r u : Nat → Word} {m heap : Memory} {f g : Flags}

/-- What the function may change: its stack, the best failed entry, the two sets, the status of
the entries, and the nodes that it returns to the allocator. -/
abbrev mostWorkParts (K : ChainPlace) (V : ChainView) (r : Nat → Word) : List (Word × Nat) :=
  tipBlocks V ++ movingParts (selectStack r) K V

/-- The memory after the function, which has returned `x`. -/
def MostWork (p : Permissions) (H : Heap (UserData p)) (K : ChainPlace) (V : ChainView)
    (r : Nat → Word) (m : Memory) (x : Word) (fin : Memory) : Prop :=
  Chosen K V x ∧ ∃ W c, SelectionAt (user p) H (selectStack r) K W fin ∧ Narrowed K V W ∧
    Selected K V W x ∧ Since H (tipBlocks V) (movingParts (selectStack r) K V) c m fin ∧
      c + unmarked K W = unmarked K V

set_option maxRecDepth 65536 in
/-- The return of the function. -/
private theorem most_exit (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4456#64, 4456)) (top : Shown (reads p) 8 (r 4, 8))
    (done : RoundsEnd p H fs K V r m u heap) :
    Leads p lib ⟨coreAMD64FindMostWorkBase + 576#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64FindMostWorkBase, r, f, m, fs⟩ (mostWorkParts K V r) fun v fin =>
        MostWork p H K V r m (v 0) fin) := by
  obtain ⟨W, c, state, u4, df, selected⟩ := done
  have ⟨code, back, s15, s14, s13, s12, s5, s3, sg, _, _⟩ := state.saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .findMostWork
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) state.trail.keeps
    ⟨selected.chosen state.narrowed state.here.sorted, W, c, state.here, state.narrowed, selected,
      state.trail, state.cost⟩

set_option maxRecDepth 65536 in
/-- `FindMostWorkChain` returns the best candidate of the `Chainstate` at RDI. -/
theorem leads_findMostWork (host : Host p lib fs) (code : ChainCode p m)
    (cover : TipCover p lib H) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4456#64, 4456)) (top : Shown (reads p) 8 (r 4, 8))
    (place : r 7 = K.state)
    (here : SelectionAt (user p) H (selectStack r) K V m) (known : KnownBlocks K.tree K.known)
    (stored : ∀ e ∈ K.known, V.status e &&& 8#64 ≠ 0#64)
    (room : ∃ k, H.room m (k + unmarked K V)) :
    Leads p lib ⟨coreAMD64FindMostWorkBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64FindMostWorkBase, r, f, m, fs⟩ (mostWorkParts K V r) fun v fin =>
        MostWork p H K V r m (v 0) fin) := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have own : Owned (reads p) (writes p) 8 (K.state + 160#64, 40) := here.tips.object
  have first := here.tips.tree.first
  have clear := here.below.2.2.2.1 _ (.head _)
  have code' := code.chain .findMostWork
  x_run code' 66
  refine leads_pause (known := fun e => Changes [(r 4 - 168#64, 168)] m e ∧
    SelectSaved p K fs r m e) ⟨by region, ?_⟩ ?_
  · refine ⟨code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
  clear code code' first
  rintro e ⟨stores, saved⟩
  have part : Part (r 4 - 168#64, 168) (selectStack r) := by region
  have since : Since H [] [(r 4 - 168#64, 168)] 0 m e := .changes stores
    (List.forall_mem_singleton.mpr (used_part (here.used (selectStack r) (.head _)) part))
  have same : Frozen (user p) m e := changes_frozen (p := user p) stores
    (by simpa using by region)
  have state : Selecting p H fs K V r m V 0 e := {
    saved := saved
    same := same
    here := here.quiet since (List.forall_mem_singleton.mpr part)
    narrowed := .refl
    trail := (since.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩)).more (by simp)
    anew := fun y mem => .inl mem
    cost := Nat.zero_add _
    stored := stored }
  clear stores since
  have ⟨code, _⟩ := saved
  have first := state.here.tips.tree.first
  have code' := code.chain .findMostWork
  x_run code' 80 569
  have next (v : Nat → Word) (g : Flags) := leads_rounds (u := v) (g := g) host cover stack room
    known state
  have finish (v : Nat → Word) (g : Flags) (fin : Memory) (done : RoundsEnd p H fs K V r m v fin) :=
    most_exit (f := f) (g := g) host link stack top done
  by_cases empty : V.tips.list.headD (K.state + 160#64) = K.state + 160#64
  · rw [ite_eq_left empty]
    rw [ite_eq_left empty] at next
    exact from_there (next _ _ (by x_fact) (by x_fact) (by x_fact) (by x_fact)) finish
  · rw [ite_eq_right empty]
    rw [ite_eq_right empty] at next
    x_run code' 80
    exact from_there (next _ _ (by x_fact) (by x_fact) (by x_fact) (by x_fact)) finish

end BtcLean.Impl.ISA.X86.Chain
