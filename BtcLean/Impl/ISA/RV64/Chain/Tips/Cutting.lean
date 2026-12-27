import BtcLean.Impl.ISA.RV64.Chain.Shape

/-!
  # The parts of a set during a search

  A search goes down the tree. It knows that the nodes on one side have the property `A`, and
  that the nodes on the other side have the property `B`.

  Checked claims:
  * `Cutting.left`, `Cutting.right`: a step to a child keeps this knowledge.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The nodes `xs` have the property `A` and the nodes `ys` have the property `B`. The search has
not looked at the nodes `zs` between them. -/
structure Cutting (t : Shape) (A B : Word → Prop) (xs zs ys : List Word) : Prop where
  /-- All nodes. -/
  order : t.list = xs ++ (zs ++ ys)
  /-- The nodes before the open part. -/
  low : ∀ x ∈ xs, A x
  /-- The nodes behind the open part. -/
  high : ∀ y ∈ ys, B y

variable {t s l : Shape} {A B : Word → Prop} {S : Word → Word → Prop} {x : Word}
  {xs ys : List Word} {red : Bool}

/-- The node `x` and its right part have the property `B`. -/
theorem Cutting.left (h : Cutting t A B xs (Shape.node red l x s).list ys)
    (sorted : t.list.Pairwise S) (up : ∀ {x y}, S x y → B x → B y) (here : B x) :
    Cutting t A B xs l.list (x :: (s.list ++ ys)) := by
  obtain ⟨order, low, high⟩ := h
  refine ⟨by simp [order, Shape.list], low, ?_⟩
  rw [order] at sorted
  simp only [Shape.list, List.append_assoc, List.cons_append, List.pairwise_append,
    List.pairwise_cons] at sorted
  have after := sorted.2.1.2.1.1
  simp only [List.mem_cons, List.mem_append]
  rintro y (rfl | mem | mem)
  · exact here
  · exact up (after y (List.mem_append_left _ mem)) here
  · exact high y mem

/-- The node `x` and its left part have the property `A`. -/
theorem Cutting.right (h : Cutting t A B xs (Shape.node red l x s).list ys)
    (sorted : t.list.Pairwise S) (down : ∀ {x y}, S x y → A y → A x) (here : A x) :
    Cutting t A B (xs ++ (l.list ++ [x])) s.list ys := by
  obtain ⟨order, low, high⟩ := h
  refine ⟨by simp [order, Shape.list], ?_, high⟩
  rw [order] at sorted
  simp only [Shape.list, List.append_assoc, List.cons_append, List.pairwise_append,
    List.pairwise_cons] at sorted
  have before := sorted.2.1.2.2
  simp only [List.mem_append, List.mem_singleton]
  rintro y (mem | mem | rfl)
  · exact low y mem
  · exact down (before y mem x (.head _)) here
  · exact here

end BtcLean.Impl.ISA.RV64.Chain
