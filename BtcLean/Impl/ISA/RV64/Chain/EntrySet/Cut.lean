import BtcLean.Impl.ISA.RV64.Chain.Shape

/-!
  # The place of an index entry in a set of entries

  Checked claims:
  * `Cut.left`, `Cut.right`: each step of the walk down the tree keeps the smaller
    addresses on one side and the larger ones on the other side.
  * `Cut.known`, `Cut.fresh`: the node before the place decides whether the set has the
    address.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The nodes `xs` have addresses up to `k` and the nodes `ys` have larger ones. The nodes
`zs` between them are open. -/
structure Cut (t : Shape) (key : Word → Word) (k : Word) (xs zs ys : List Word) : Prop where
  /-- All nodes. -/
  order : t.list = xs ++ (zs ++ ys)
  /-- The nodes before the place. -/
  low : ∀ x ∈ xs, (key x).toNat ≤ k.toNat
  /-- The nodes behind the place. -/
  high : ∀ y ∈ ys, k.toNat < (key y).toNat

variable {t s : Shape} {key : Word → Word} {k x : Word} {xs ys : List Word}

/-- The node `x` and its right subtree have larger addresses. -/
theorem Cut.left {red : Bool} {l : Shape} (h : Cut t key k xs (Shape.node red l x s).list ys)
    (sorted : t.list.Pairwise fun x y => (key x).toNat < (key y).toNat)
    (less : k.toNat < (key x).toNat) : Cut t key k xs l.list (x :: (s.list ++ ys)) := by
  obtain ⟨order, low, high⟩ := h
  refine ⟨by simp [order, Shape.list], low, ?_⟩
  rw [order] at sorted
  simp only [Shape.list, List.append_assoc, List.cons_append, List.pairwise_append,
    List.pairwise_cons] at sorted
  have after := sorted.2.1.2.1.1
  simp only [List.mem_cons, List.mem_append]
  rintro y (rfl | mem | mem)
  · exact less
  · exact less.trans (after y (List.mem_append_left _ mem))
  · exact high y mem

/-- The node `x` and its left subtree do not have larger addresses. -/
theorem Cut.right {red : Bool} {l : Shape} (h : Cut t key k xs (Shape.node red l x s).list ys)
    (sorted : t.list.Pairwise fun x y => (key x).toNat < (key y).toNat)
    (more : (key x).toNat ≤ k.toNat) : Cut t key k (xs ++ (l.list ++ [x])) s.list ys := by
  obtain ⟨order, low, high⟩ := h
  refine ⟨by simp [order, Shape.list], ?_, high⟩
  rw [order] at sorted
  simp only [Shape.list, List.append_assoc, List.cons_append, List.pairwise_append,
    List.pairwise_cons] at sorted
  have before := sorted.2.1.2.2
  simp only [List.mem_append, List.mem_singleton]
  rintro y (mem | mem | rfl)
  · exact low y mem
  · exact (before y mem x (.head _)).le.trans more
  · exact more

/-- The set has the address if the node before the place does not have a smaller one. -/
theorem Cut.known (h : Cut t key k (xs ++ [x]) [] ys) (more : k.toNat ≤ (key x).toNat) :
    k ∈ t.list.map key :=
  List.mem_map.mpr ⟨x, by simp [h.order], BitVec.eq_of_toNat_eq ((h.low x (by simp)).antisymm more)⟩

/-- The set does not have the address if the node before the place has a smaller one. -/
theorem Cut.fresh (h : Cut t key k (xs ++ [x]) [] ys)
    (sorted : t.list.Pairwise fun x y => (key x).toNat < (key y).toNat)
    (less : (key x).toNat < k.toNat) :
    (∀ y ∈ xs ++ [x], (key y).toNat < k.toNat) ∧ k ∉ t.list.map key := by
  obtain ⟨order, _, high⟩ := h
  rw [List.nil_append] at order
  have all : ∀ y ∈ xs ++ [x], (key y).toNat < k.toNat := by
    rw [order] at sorted
    intro y mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ((List.pairwise_append.mp (List.pairwise_append.mp sorted).1).2.2 y mem x
        (.head _)).trans less
    · rwa [List.mem_singleton.mp mem]
  refine ⟨all, fun mem => ?_⟩
  obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
  rw [order] at inside
  rcases List.mem_append.mp inside with mem | mem
  · exact lt_irrefl _ (all y mem)
  · exact lt_irrefl _ (high y mem)

/-- No smaller address is in the set. -/
theorem Cut.first (h : Cut t key k [] [] ys) : k ∉ t.list.map key := fun mem => by
  obtain ⟨y, inside, rfl⟩ := List.mem_map.mp mem
  exact lt_irrefl _ (h.high y (by simpa [h.order] using inside))

end BtcLean.Impl.ISA.RV64.Chain
