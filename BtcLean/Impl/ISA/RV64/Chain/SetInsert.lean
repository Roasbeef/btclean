import BtcLean.Impl.ISA.RV64.Chain.SetAdd

/-!
  # The insertion into a set of outpoints in Core on RV64

  Checked claims:
  * `leads_setInsert`: the function tells whether the set already has the outpoint.
    If not, the set has it afterwards.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m1 m mid heap fin : Memory}
  {r u : Nat → Word} {cell h x y : Word} {t : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat} {post : State → Prop} {xs ys : List Word}

/-- The result of the insertion. The lowest byte of A11 tells whether the outpoint is
new. -/
def InsertResult (p : Permissions) (H : Heap (Data p)) (h : Word) (t : Shape)
    (key : Word → OutPoint) (k : OutPoint) (m1 : Memory) (q : Nat → Word) (heap : Memory) : Prop :=
  (k ∈ t.list.map key ∧ (q 11).setWidth 8 = 0#8 ∧ SetAt p H h t key m1 heap) ∨
    (k ∉ t.list.map key ∧ (q 11).setWidth 8 = 1#8 ∧ Inserted p H h t key k m1 heap)

/-- The node before the place decides whether the set has the outpoint. -/
theorem Split.last {j : Word} (split : Split t key k (xs ++ [j]) [] ys)
    (sorted : t.list.Pairwise fun x y => keyOf (key x) < keyOf (key y)) :
    (keyOf (key j) < keyOf k → (∀ y ∈ xs ++ [j], keyOf (key y) < keyOf k) ∧ k ∉ t.list.map key) ∧
      (¬keyOf (key j) < keyOf k → k ∈ t.list.map key) := by
  obtain ⟨order, low, high⟩ := split
  rw [List.nil_append] at order
  have before (y : Word) (mem : y ∈ xs) : keyOf (key y) < keyOf (key j) := by
    rw [order] at sorted
    exact (List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2 y mem j (.head _)
  constructor
  · intro less
    have all : ∀ y ∈ xs ++ [j], keyOf (key y) < keyOf k := by
      intro y mem
      rcases List.mem_append.mp mem with mem | mem
      · exact (before y mem).trans less
      · rwa [List.mem_singleton.mp mem]
    refine ⟨all, fun mem => ?_⟩
    obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
    rw [order] at inside
    rcases List.mem_append.mp inside with mem | mem
    · exact lt_irrefl _ (all y mem)
    · exact lt_irrefl _ (high y mem)
  · intro no
    have same : key j = k := keyOf_injective (le_antisymm (not_lt.mp (low j (by simp)))
      (not_lt.mp no))
    exact List.mem_map.mpr ⟨j, by simp [order], same⟩

/-- The return of the function. A14 tells whether the outpoint is new. -/
theorem insertReturn (site : InsertSite p H h t key k R c r m1 m)
    (saved : InsertSaved p lib cell r heap) (regs : InsertRegs cell h r u)
    (step : Since H [] (insertRanges h t r) 1 m heap)
    (result : k ∈ t.list.map key ∧ u 14 = 0#64 ∧ SetAt p H h t key m1 heap ∨
      k ∉ t.list.map key ∧ u 14 = 1#64 ∧ Inserted p H h t key k m1 heap) :
    Leads p lib ⟨coreRV64SetInsertBase + 340#64, u, heap⟩
      (Handed H ⟨coreRV64SetInsertBase, r, m⟩ (insertRanges h t r) fun q heap =>
        Since H [] (insertRanges h t r) 1 m heap ∧ InsertResult p H h t key k m1 q heap) := by
  obtain ⟨link, stack, stackTaken, _, before, set, gap, _, _, _⟩ := site
  refine insertExit stack saved regs fun q fin _ q11 q2 kept stores => ?_
  have part : Part (r 2 - 80#64, 8) (r 2 - 4192#64, 4192) := by region
  have own : ∀ q ∈ [(r 2 - 80#64, 8)], H.Owned m1 q.1 q.2 := by
    simpa using taken_part stackTaken part
  have last : Since H [] [(r 2 - 80#64, 8)] 0 heap fin := .changes stores (by
    simpa using step.owned (before.owned (taken_part stackTaken part)))
  have mine : H.Owned heap h 40 := step.owned (before.owned set.taken)
  have away : ∀ q ∈ [(r 2 - 80#64, 8)], Apart q (h, 40) := by simpa using gap.mono part
  have all : Since H [] (insertRanges h t r) 1 m fin := step.before last fun q mem =>
    ⟨(r 2 - 4192#64, 4192), by simp [insertRanges], by
      rw [List.mem_singleton.mp mem]
      exact part⟩
  refine handed_back link rfl q2 kept all.keeps ⟨all, ?_⟩
  rcases result with ⟨known, u14, set⟩ | ⟨new, u14, t', key', set, perm⟩
  · exact .inl ⟨known, by rw [q11, u14]; rfl, set.since mine last own away⟩
  · exact .inr ⟨new, by rw [q11, u14]; rfl, t', key', set.since mine last own away, perm⟩

/-- A step that costs more. -/
theorem Walking.wide (walk : Walking p lib H cell h t key k r m1 m u heap) :
    Since H [] (insertRanges h t r) 1 m heap :=
  (walk.step.parts fun q mem => ⟨q, by simp_all [insertRanges], .refl⟩).less (by decide)

/-- The outpoint is new and A22 is the parent of its node. -/
theorem insertNew (cover : SetCover p lib H) (site : InsertSite p H h t key k R c r m1 m)
    (walk : Walking p lib H cell h t key k r m1 m u heap) (split : Split t key k xs [] ys)
    (strict : ∀ y ∈ xs, keyOf (key y) < keyOf k) (u22 : u 22 = y)
    (place : ys.head? = some y ∧ readLE heap (y + 16#64) 8 = 0#64 ∨
      xs.getLast? = some y ∧ readLE heap (y + 24#64) 8 = 0#64) :
    Leads p lib ⟨coreRV64SetInsertBase + 180#64, u, heap⟩
      (Handed H ⟨coreRV64SetInsertBase, r, m⟩ (insertRanges h t r) fun q heap =>
        Since H [] (insertRanges h t r) 1 m heap ∧ InsertResult p H h t key k m1 q heap) := by
  have order : t.list = xs ++ ys := by simpa using split.order
  have new : k ∉ t.list.map key := fun mem => by
    obtain ⟨z, inside, rfl⟩ := List.mem_map.mp mem
    rw [order] at inside
    rcases List.mem_append.mp inside with mem | mem
    · exact lt_irrefl _ (strict z mem)
    · exact lt_irrefl _ (split.high z mem)
  have mem : y ∈ t.list := by
    rw [order]
    rcases place with ⟨first, _⟩ | ⟨last, _⟩
    · exact List.mem_append_right _ (List.mem_of_mem_head? first)
    · exact List.mem_append_left _ (List.mem_of_getLast? last)
  refine leads_side cover site walk mem u22 fun w mid walk w22 copies side => ?_
  have here := copies y mem
  have side : Side t h (w 22) (w 18) xs ys mid := by
    rw [w22]
    rcases side with ⟨w18, less⟩ | ⟨w18, more⟩
    · rcases place with ⟨first, free⟩ | ⟨last, _⟩
      · exact .inl ⟨w18, .inr ⟨first, by rv_fact⟩⟩
      · exact absurd less (split.low y (List.mem_of_getLast? last))
    · rcases place with ⟨first, _⟩ | ⟨last, free⟩
      · exact absurd (split.high y (List.mem_of_mem_head? first)) more
      · exact .inr ⟨w18, last, by rv_fact⟩
  exact leads_add cover site walk split strict side fun w fin saved regs w14 step inserted =>
    insertReturn site saved regs step (.inr ⟨new, w14, inserted⟩)

/-- The comparison with the node `x` before the place, and what follows. -/
theorem insertAfter (cover : SetCover p lib H) (site : InsertSite p H h t key k R c r m1 m)
    (walk : Walking p lib H cell h t key k r m1 m u heap)
    (split : Split t key k (xs ++ [x]) [] ys) (u8 : u 8 = x) (u18 : u 18 = x + 32#64)
    (u22 : u 22 = y) (place : ys.head? = some y ∧ readLE heap (y + 16#64) 8 = 0#64 ∨
      (xs ++ [x]).getLast? = some y ∧ readLE heap (y + 24#64) 8 = 0#64) :
    Leads p lib ⟨coreRV64SetInsertBase + 126#64, u, heap⟩
      (Handed H ⟨coreRV64SetInsertBase, r, m⟩ (insertRanges h t r) fun q heap =>
        Since H [] (insertRanges h t r) 1 m heap ∧ InsertResult p H h t key k m1 q heap) := by
  have order : t.list = xs ++ [x] ++ ys := by simpa using split.order
  obtain ⟨new, old⟩ := split.last walk.set.sorted
  refine leads_probe cover site walk (by simp [order]) u8 u18
    (fun w fin walk w22 copies less => ?_) fun w fin walk w14 no =>
      insertReturn site walk.saved walk.regs walk.wide (.inl ⟨old no, w14, walk.set⟩)
  refine insertNew cover site walk split (new less).1 (w22.trans u22) ?_
  rcases place with ⟨first, free⟩ | ⟨last, free⟩
  · have here := copies y (by simp [order, List.mem_of_mem_head? first])
    exact .inl ⟨first, by rv_fact⟩
  · have here := copies y (by
      rw [order]
      exact List.mem_append_left _ (List.mem_of_getLast? last))
    exact .inr ⟨last, by rv_fact⟩

/-- The nodes are movable for the tree functions. -/
theorem Walking.movable (walk : Walking p lib H cell h t key k r m1 m u heap)
    (site : InsertSite p H h t key k R c r m1 m) :
    Movable p (r 2 - 96#64 - 4096#64, 4096) (h :: t.list) := by
  have set := walk.set
  have object := set.object
  have gap := site.gap
  have stack := site.stack
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by region, fun y mem => by have := set.own y mem; region⟩
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by region, fun y mem => by
      have := set.own y mem
      have := set.gap site.stackTaken mem
      region⟩
  · simp only [List.pairwise_cons]
    exact ⟨fun y mem => ((set.gap set.taken mem).mono (.head (by decide))).mono_right
      (.head (by decide)), set.apart.imp fun apart =>
        (apart.mono (.head (by decide))).mono_right (.head (by decide))⟩

set_option maxRecDepth 65536 in
/-- What follows the walk. -/
theorem insertWalked (cover : SetCover p lib H) (site : InsertSite p H h t key k R c r m1 m)
    (placed : Descended p lib H cell h t key k r m1 m u heap) :
    Leads p lib ⟨coreRV64SetInsertBase + 120#64, u, heap⟩
      (Handed H ⟨coreRV64SetInsertBase, r, m⟩ (insertRanges h t r) fun q heap =>
        Since H [] (insertRanges h t r) 1 m heap ∧ InsertResult p H h t key k m1 q heap) := by
  obtain ⟨walk, u18, xs, ys, split, place⟩ := placed
  have order : t.list = xs ++ ys := by simpa using split.order
  have walk' := walk
  obtain ⟨saved, ⟨u2, u9, u19, u20, u21, kept⟩, step, later, set, holds⟩ := walk'
  have code' := saved.code .setInsert
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨y, u8⟩ : ∃ y, u 8 = y := ⟨_, rfl⟩
  rw [u8] at u18 place
  rcases place with ⟨u14, first, free⟩ | ⟨u14, last, free⟩
  · rv_run code' 126 180
    have headerIs := site.header
    have object := set.object
    have stack := site.stack
    have link := site.link
    subst headerIs
    rv_run code' 126 180
    have front : readLE heap (r 10 + 24#64) 8 = t.list.headD (r 10 + 8#64) := by
      have := set.tree.first
      rwa [BitVec.add_assoc] at this
    obtain ⟨ws, rfl⟩ : ∃ ws, ys = y :: ws := by
      cases ys with
      | nil => simp at first
      | cons z ws => exact ⟨ws, by simpa using first⟩
    rw [front]
    refine leads_branch (fun same => ?_) fun differs => ?_
    · have none : xs = [] := by
        cases xs with
        | nil => rfl
        | cons z zs =>
          rw [order] at same
          obtain rfl : z = y := by simpa using same
          have := set.apart
          rw [order, List.cons_append, List.pairwise_cons] at this
          exact absurd (hits_offset (i := 0) (by decide))
            (this.1 z (by simp) _ (hits_offset (i := 0) (by decide)))
      subst none
      exact insertNew cover site { walk with regs := by constructor <;> rv_fact } split (by simp)
        (by rv_fact) (.inl ⟨first, free⟩)
    · obtain ⟨zs, j, rfl⟩ : ∃ zs j, xs = zs ++ [j] := by
        rcases List.eq_nil_or_concat xs with rfl | ⟨zs, j, rfl⟩
        · exact absurd (by simp [order]) differs
        · exact ⟨zs, j, by simp⟩
      have movable (w : Nat → Word) (w2 : w 2 = r 2 - 96#64) :
          Movable p (w 2 - 4096#64, 4096) ((r 10 + 8#64) :: t.list) := by
        rw [w2]
        exact walk.movable site
      rv_run code'
      rv_call (leads_before (t := t) (h := r 10 + 8#64) (xs := zs) (x := j) (y := y) (ys := ws)
        cover.trees (own := movable _ ?_) (tree := set.tree) (order := by simp [order]))
        with q out changes q10
      have copies := walk.copies site changes
      have walk := walk.call site (w := q) (by constructor <;> rv_fact) changes
      obtain ⟨v2, v9, v19, v20, v21, kept⟩ := walk.regs
      have here := copies y (by simp [order])
      rv_run code' 126
      exact insertAfter cover site { walk with regs := by constructor <;> rv_fact } split
        (by rv_fact) (by rv_fact) (by rv_fact) (.inl ⟨rfl, by rv_fact⟩)
  · obtain ⟨zs, rfl⟩ : ∃ zs, xs = zs ++ [y] := by
      obtain ⟨zs, rfl⟩ := List.getLast?_eq_some_iff.mp last
      exact ⟨zs, rfl⟩
    rv_run code' 126
    refine insertAfter cover site { walk with regs := by constructor <;> rv_fact } split
      (by rv_fact) (by rv_fact) (by rv_fact) (.inr ⟨last, free⟩)

set_option maxRecDepth 65536 in
/-- `std::set<COutPoint>::insert` adds an outpoint if the set does not have it. -/
theorem leads_setInsert (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : SetCover p lib H) (site : InsertSite p H h t key k R c r m1 m) :
    Leads p lib ⟨coreRV64SetInsertBase, r, m⟩ (Handed H ⟨coreRV64SetInsertBase, r, m⟩
      (insertRanges h t r) fun q heap => Since H [] (insertRanges h t r) 1 m heap ∧
        InsertResult p H h t key k m1 q heap) := by
  have code' := code .setInsert
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have site' := site
  obtain ⟨link, stack, stackTaken, headerIs, before, set, gap, given, holds, room⟩ := site'
  subst headerIs
  have object := set.object
  have later : Later p m m := .refl
  rv_run code'
  refine leads_pause (known := fun fin => InsertSaved p lib cell r fin ∧
    Changes [(r 2 - 4192#64, 4192)] m fin ∧ Later p m fin) ⟨?_, by region, by assumption⟩ ?_
  · constructor <;> rv_fact
  rintro fin ⟨saved, stores, later⟩
  have step : Since H [] [(r 2 - 4192#64, 4192)] 0 m fin :=
    .changes stores (by simpa using before.owned stackTaken)
  have holds := holds.copied (fixed_copy later given.fixed)
  have same : Copy m fin (r 10 + 8#64) (r 10 + 8#64) 40 :=
    changes_copy stores (by simpa using gap)
  have root : readLE m (r 10 + 16#64) 8 = readLE fin (r 10 + 8#64 + 8#64) 8 := by rv_fact
  have set := set.since (before.owned set.taken) step (by simpa using stackTaken)
    (by simpa using gap)
  have tree := set.tree.tree
  rw [root]
  refine leads_branch (fun empty => ?_) fun some => ?_
  · rw [empty] at tree
    have leaf := tree.empty
    subst leaf
    have first : readLE m (r 10 + 24#64) 8 = r 10 + 8#64 := by
      have := site.set.tree.first
      rwa [BitVec.add_assoc] at this
    have code' := saved.code .setInsert
    rv_run code' 246
    rv_run code' 246
    change Leads p lib ⟨coreRV64SetInsertBase + 246#64, _, _⟩ _
    refine leads_add cover site (xs := []) (ys := []) ⟨saved, ?_, step, later, set, holds⟩
      ⟨rfl, by simp, by simp⟩ (by simp) ?_
      fun w fin saved regs w14 step inserted => insertReturn site saved regs step
        (.inr ⟨by simp [Shape.list], w14, inserted⟩)
    · constructor <;> rv_fact
    · exact .inl ⟨by rv_fact, .inl ⟨rfl, by rv_fact⟩⟩
  · refine (leads_descend cover site (xs := []) (ys := []) (s := t) ⟨saved, ?_, step, later, set,
      holds⟩ ⟨by simp, by simp, by simp⟩ tree (by rv_fact) some).bind ?_
    · constructor <;> rv_fact
    rintro ⟨_, u, mid⟩ ⟨pc, placed⟩
    dsimp only at pc placed
    subst pc
    exact insertWalked cover site placed

end BtcLean.Impl.ISA.RV64.Chain
