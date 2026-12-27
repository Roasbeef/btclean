import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionAt

/-!
  # Steps of the choice of the best chain in Core on RV64

  Checked claims:
  * `SelectionAt.still`: the ranges that change are apart from those that do not.
  * `SelectionAt.moved`: the memory survives a step that does not change the latter ranges.
  * `SelectionAt.step`: the same for a step that adds no candidate.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The ranges that may change: the stack, the pointer to the best failed entry, the two sets,
and the status of each entry. -/
def movingParts (S : Word × Nat) (K : ChainPlace) (V : ChainView) : List (Word × Nat) :=
  S :: (K.chainman + 24#64, 8) :: (setParts (K.state + 160#64) V.tips.list ++
    (setParts (K.manager + 128#64) V.changed.list ++ K.known.map (· + 88#64, 4)))

/-- The ranges that do not change: the pointers in the `Chainstate`, the active chain, and the
other fields of each entry. -/
def stillParts (K : ChainPlace) (V : ChainView) : List (Word × Nat) :=
  (K.state + 72#64, 32) :: (V.array, 8 * V.active.length) ::
    (K.known.map (·, 88) ++ K.known.map (· + 92#64, 60))

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {K : ChainPlace}
  {V : ChainView} {T D : Shape} {key tip s : Word → Word} {best : Word} {m heap : Memory}
  {gone W : List (Word × Nat)} {c : Nat}

/-- The ranges that change are apart from those that do not. -/
theorem SelectionAt.still (h : SelectionAt p H S K V m) :
    ∀ q ∈ movingParts S K V, ∀ f ∈ stillParts K V, Apart q f := by
  have apart := h.apart
  have turn : Std.Symm Apart := ⟨fun _ _ gap => gap.symm⟩
  have status (e : Word) : Part (e + 88#64, 4) (e, 152) :=
    .at_ (s := (e, 152)) 88#64 4 (Nat.le_of_ble_eq_true rfl)
  have front (e : Word) : Part (e, 88) (e, 152) := .head (by decide)
  have back (e : Word) : Part (e + 92#64, 60) (e, 152) :=
    .at_ (s := (e, 152)) 92#64 60 (Nat.le_of_ble_eq_true rfl)
  simp only [selectionParts, List.pairwise_cons, List.pairwise_append, List.forall_mem_cons,
    List.forall_mem_append, List.forall_mem_map] at apart
  obtain ⟨⟨s1, s2, _, _, _, s6⟩, ⟨a1, a2, a3, a4, a5⟩, ⟨b2, b3, b4, b5⟩, ⟨_, _, c5⟩, _,
    ⟨_, entries, d5⟩, e5⟩ := apart
  have mine (e : Word) (mem : e ∈ K.known) (x : Word) (other : x ∈ K.known) :
      Apart (e + 88#64, 4) (x, 88) ∧ Apart (e + 88#64, 4) (x + 92#64, 60) := by
    by_cases same : e = x
    · subst same
      exact ⟨by region, by region⟩
    · have gap := (List.pairwise_map.mp entries).forall mem other same
      exact ⟨(gap.mono (status e)).mono_right (front x),
        (gap.mono (status e)).mono_right (back x)⟩
  simp only [movingParts, stillParts, List.forall_mem_cons, List.forall_mem_append,
    List.forall_mem_map]
  exact ⟨⟨s1, s2, fun x mem => (s6 x mem).mono_right (front x), fun x mem =>
      (s6 x mem).mono_right (back x)⟩,
    ⟨a2.symm, b2.symm, fun x mem => (c5 x mem).mono_right (front x), fun x mem =>
      (c5 x mem).mono_right (back x)⟩,
    fun q mem => ⟨(a3 q mem).symm, (b3 q mem).symm,
      fun x inside => ((e5 q mem).2 x inside).mono_right (front x),
      fun x inside => ((e5 q mem).2 x inside).mono_right (back x)⟩,
    fun q mem => ⟨(a4 q mem).symm, (b4 q mem).symm,
      fun x inside => (d5 q mem x inside).mono_right (front x),
      fun x inside => (d5 q mem x inside).mono_right (back x)⟩,
    fun e mem => ⟨((a5 e mem).mono_right (status e)).symm,
      ((b5 e mem).mono_right (status e)).symm, fun x other => (mine e mem x other).1,
      fun x other => (mine e mem x other).2⟩⟩

/-- The memory after a step. The nodes of the trees `T` and `D` are from the old trees, or they
were not in use before the step. -/
theorem SelectionAt.moved (h : SelectionAt p H S K V m)
    (step : Since H gone W c m heap)
    (clear : ∀ q ∈ gone ++ W, ∀ f ∈ stillParts K V, Apart q f)
    (lost : ∀ q ∈ gone, ∃ x ∈ V.tips.list, q = (x, 40))
    (tips : NodesAt p H (K.state + 160#64) T tip heap)
    (joined : ∀ y ∈ T.list, y ∈ V.tips.list ∨ Unused H m (y, 40))
    (sorted : T.list.Pairwise fun x y => K.tree.ranks.Less (tip x) (tip y))
    (known : ∀ x ∈ T.list, tip x ∈ K.known)
    (count : readLE heap (K.state + 192#64) 8 = BitVec.ofNat 64 T.list.length)
    (dirty : PointersAt p H (K.manager + 128#64) D key heap)
    (grown : ∀ y ∈ D.list, y ∈ V.changed.list ∨ Unused H m (y, 40))
    (cross : ∀ q ∈ setParts (K.state + 160#64) T.list,
      ∀ r ∈ setParts (K.manager + 128#64) D.list, Apart q r)
    (status : ∀ e ∈ K.known, readLE heap (e + 88#64) 4 = s e)
    (worst : readLE heap (K.chainman + 24#64) 8 = best)
    (worstAt : best ≠ 0#64 → Shown p.readable 4 (best + 40#64, 32) ∧
      Apart S (best + 40#64, 32)) :
    SelectionAt p H S K { V with
      tips := T, key := tip, changed := D, changedKey := key, status := s, worst := best }
      heap := by
  have own := h.used
  have apart := h.apart
  have copy (f : Word × Nat) (mem : f ∈ stillParts K V) (own : H.Owned m f.1 f.2) :
      Copy m heap f.1 f.1 f.2 := fun _ lt =>
    step.keeps.byte own (fun q within => (clear q within f mem).reads) lt
  have keep (f : Word × Nat) (own : H.Owned m f.1 f.2) (gap : ∀ x ∈ V.tips.list, Apart (x, 40) f) :
      H.Owned heap f.1 f.2 := fun i lt => step.used _ (own i lt) (outside_iff.mpr
    fun q mem hit => by
      obtain ⟨x, node, rfl⟩ := lost q mem
      exact gap x node _ hit (hits_offset lt))
  simp only [selectionParts, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    at own
  simp only [selectionParts, List.pairwise_cons, List.pairwise_append, List.forall_mem_cons,
    List.forall_mem_append, List.forall_mem_map] at apart
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := own
  obtain ⟨⟨s1, s2, s3, s4, s5, s6⟩, ⟨a1, a2, a3, a4, a5⟩, ⟨b2, b3, b4, b5⟩, ⟨c3, c4, c5⟩,
    d1, ⟨d2, entries, d5⟩, e5⟩ := apart
  have fields : Copy m heap (K.state + 72#64) (K.state + 72#64) 32 :=
    copy (K.state + 72#64, 32) (.head _) o2
  have vector : Copy m heap V.array V.array (8 * V.active.length) :=
    copy (V.array, 8 * V.active.length) (.tail _ (.head _)) o3
  have front (e : Word) (mem : e ∈ K.known) : Copy m heap e e 88 := copy (e, 88)
    (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (f := (·, 88)) mem))))
    (used_part (o7 e mem) (.head (k := 88) (by decide : 88 ≤ 152)))
  have back (e : Word) (mem : e ∈ K.known) : Copy m heap (e + 92#64) (e + 92#64) 60 :=
    copy (e + 92#64, 60) (.tail _ (.tail _ (List.mem_append_right _
      (List.mem_map_of_mem (f := (· + 92#64, 60)) mem))))
      (used_part (o7 e mem) (.at_ (s := (e, 152)) 92#64 60 (Nat.le_of_ble_eq_true rfl)))
  obtain ⟨_, _, _, _, _, all, shown, manager, chainman, first, last, short, array, items,
    slot, _, _, _, _⟩ := h
  refine ⟨tips, sorted, count, known, dirty,
    fun e mem => (all e mem).copied (front e mem) (back e mem) (status e mem), shown, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, short, array, fun i e item => ?_, slot, worst, worstAt,
    ?_, ?_⟩
  · have lt : i < V.active.length := (List.getElem?_eq_some_iff.mp item).1
    have := copy_slice (o := 8 * i) (k := 8) vector (by omega)
    have old := items i e item
    rv_fact
  · have tipsUsed := tips.used
    have dirtyUsed := dirty.used
    simp only [selectionParts, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    have node (x : Word) (mem : x ∈ V.tips.list) :
        (x, 40) ∈ setParts (K.state + 160#64) V.tips.list := node_part mem
    exact ⟨keep S o1 fun x mem => (s4 _ (node x mem)).symm,
      keep (K.state + 72#64, 32) o2 fun x mem => (a3 _ (node x mem)).symm,
      keep (V.array, 8 * V.active.length) o3 fun x mem => (b3 _ (node x mem)).symm,
      keep (K.chainman + 24#64, 8) o4 fun x mem => (c3 _ (node x mem)).symm, tipsUsed, dirtyUsed,
      fun e mem => keep (e, 152) (o7 e mem) fun x inside => (e5 _ (node x inside)).2 e mem⟩
  · have more {h : Word} {xs ys : List Word} (sub : ∀ y ∈ ys, y ∈ xs ∨ Unused H m (y, 40))
        (f : Word × Nat) (own : H.Owned m f.1 f.2) (gap : ∀ q ∈ setParts h xs, Apart f q) :
        ∀ q ∈ setParts h ys, Apart f q := by
      intro q mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact gap _ (.head _)
      · obtain ⟨y, node, rfl⟩ := List.mem_map.mp mem
        rcases sub y node with old | fresh
        · exact gap _ (node_part old)
        · exact (fresh.apart own).symm
    simp only [selectionParts, List.pairwise_cons, List.pairwise_append, List.forall_mem_cons,
      List.forall_mem_append, List.forall_mem_map]
    exact ⟨⟨s1, s2, s3, more joined S o1 s4, more grown S o1 s5, s6⟩,
      ⟨a1, a2, more joined (K.state + 72#64, 32) o2 a3, more grown (K.state + 72#64, 32) o2 a4,
        a5⟩,
      ⟨b2, more joined (V.array, 8 * V.active.length) o3 b3,
        more grown (V.array, 8 * V.active.length) o3 b4, b5⟩,
      ⟨more joined (K.chainman + 24#64, 8) o4 c3, more grown (K.chainman + 24#64, 8) o4 c4, c5⟩,
      tips.apart,
      ⟨dirty.apart, entries, fun q mem e inside => ((more grown (e, 152) (o7 e inside)
        fun r mem => (d5 r mem e inside).symm) q mem).symm⟩,
      fun q mem => ⟨cross q mem, fun e inside => ((more joined (e, 152) (o7 e inside)
        fun r mem => ((e5 r mem).2 e inside).symm) q mem).symm⟩⟩

/-- The memory after a step. The tree `T` has some of the candidates. The nodes of the
tree `D` are from the set of changed entries, or they were not in use before the step. -/
theorem SelectionAt.step (h : SelectionAt p H S K V m)
    (step : Since H gone W c m heap)
    (inside : ∀ q ∈ gone ++ W, ∃ r ∈ movingParts S K V, Part q r)
    (lost : ∀ q ∈ gone, ∃ x ∈ V.tips.list, q = (x, 40))
    (tips : NodesAt p H (K.state + 160#64) T V.key heap)
    (sub : T.list.Sublist V.tips.list)
    (count : readLE heap (K.state + 192#64) 8 = BitVec.ofNat 64 T.list.length)
    (dirty : PointersAt p H (K.manager + 128#64) D key heap)
    (grown : ∀ y ∈ D.list, y ∈ V.changed.list ∨ Unused H m (y, 40))
    (status : ∀ e ∈ K.known, readLE heap (e + 88#64) 4 = s e)
    (worst : readLE heap (K.chainman + 24#64) 8 = best)
    (worstAt : best ≠ 0#64 → Shown p.readable 4 (best + 40#64, 32) ∧
      Apart S (best + 40#64, 32)) :
    SelectionAt p H S K { V with
      tips := T, changed := D, changedKey := key, status := s, worst := best } heap := by
  refine h.moved step (fun q within f mem => by
    obtain ⟨r, moving, part⟩ := inside q within
    exact (h.still r moving f mem).mono part) lost tips (fun y mem => .inl (sub.subset mem))
    (h.sorted.sublist sub) (fun x mem => h.known x (sub.subset mem)) count dirty grown
    (fun q mem r node => ?_) status worst worstAt
  have old := ((sub.map fun x => (x, 40)).cons_cons (K.state + 160#64, 40)).mem mem
  rcases List.mem_cons.mp node with rfl | node
  · exact (h.beside.2.2.2.1 q old).1 _ (.head _)
  · obtain ⟨y, one, rfl⟩ := List.mem_map.mp node
    rcases grown y one with same | fresh
    · exact (h.beside.2.2.2.1 q old).1 _ (node_part same)
    · exact (fresh.apart (h.tips.used q old)).symm

end BtcLean.Impl.ISA.RV64.Chain
