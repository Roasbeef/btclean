import BtcLean.Impl.ISA.RV64.Chain.CoreModel.TreeBefore
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.TreeMade

/-!
  # The contract of the tree functions has an answer

  Checked claims:
  * `before_unique`, `GraftPlace.unique`, `exists_grafted`: the memory determines the answer, and
    there is one. These claims hold for each machine.
  * `treeLibrary_live`: every call that meets the conditions of `treeLibrary` has a reply that
    the contract allows.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry heapScratch)
open Wide

variable {m : Memory} {t t' : Shape} {xs ys xs' ys' l : List Word} {h a b c x : Word}

private theorem links_ne (h : Apart (links a) (links b)) : a ≠ b := by
  rintro rfl
  exact h a (by simp [Hits]) (by simp [Hits])

private theorem nodup (h : l.Pairwise fun x y => Apart (links x) (links y)) : l.Nodup :=
  h.imp links_ne

/-- A list has only one place in front of a node. -/
private theorem split_before {us vs : List Word} (nodup : (xs ++ c :: us).Nodup)
    (eq : xs ++ c :: us = xs' ++ c :: vs) : xs = xs' ∧ c :: us = c :: vs := by
  have := List.append_inj eq ?_
  · exact this
  · have one := List.idxOf_append_of_notMem (l₂ := c :: us)
      (fun mem => (List.nodup_append.mp nodup).2.2 c mem c (.head _) rfl)
    rw [eq] at nodup
    have two := List.idxOf_append_of_notMem (l₂ := c :: vs)
      (fun mem => (List.nodup_append.mp nodup).2.2 c mem c (.head _) rfl)
    rw [eq] at one
    simp only [List.idxOf_cons_self, Nat.add_zero] at one two
    omega

/-- The node before `y` is unique. -/
theorem before_unique {y : Word} {h' x' : Word} (one : SetHeader m h t) (two : SetHeader m h' t')
    (apart : t.list.Pairwise fun x y => Apart (links x) (links y))
    (apart' : t'.list.Pairwise fun x y => Apart (links x) (links y))
    (order : t.list = xs ++ x :: y :: ys) (order' : t'.list = xs' ++ x' :: y :: ys') : x = x' :=
  Before.unique (Planted.before one.tree (nodup apart) order)
    (Planted.before two.tree (nodup apart') order')

/-- The place of a new node in the tree. The number `d` tells whether the node becomes the left
child of `y`. -/
def GraftPlace (m : Memory) (h d y : Word) (t : Shape) (xs ys : List Word) : Prop :=
  (d = 1#64 ∧ (t = .leaf ∧ y = h ∨ ys.head? = some y ∧ readLE m (y + 16#64) 8 = 0#64)) ∨
    (d = 0#64 ∧ xs.getLast? = some y ∧ readLE m (y + 24#64) 8 = 0#64)

/-- The memory determines the tree and the place of the new node. -/
theorem GraftPlace.unique {d y : Word} (place : GraftPlace m h d y t xs ys)
    (place' : GraftPlace m h d y t' xs' ys') (one : SetHeader m h t) (two : SetHeader m h t')
    (apart : t.list.Pairwise fun x y => Apart (links x) (links y)) (order : t.list = xs ++ ys)
    (order' : t'.list = xs' ++ ys') : t = t' ∧ xs = xs' ∧ ys = ys' := by
  obtain rfl := Planted.unique one.tree two.tree
  refine ⟨rfl, ?_⟩
  have distinct := nodup apart
  have same := order.symm.trans order'
  rw [order] at distinct
  have empty (h : t = .leaf) : xs = xs' ∧ ys = ys' := by
    have a := order
    have b := order'
    rw [h, Shape.list] at a b
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp a.symm
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp b.symm
    exact ⟨rfl, rfl⟩
  rcases place with ⟨left, leaf | ⟨next, _⟩⟩ | ⟨right, last, _⟩
  · exact empty leaf.1
  · rcases place' with ⟨_, leaf | ⟨next', _⟩⟩ | ⟨right, _⟩
    · exact empty leaf.1
    · obtain ⟨us, rfl⟩ := List.head?_eq_some_iff.mp next
      obtain ⟨vs, rfl⟩ := List.head?_eq_some_iff.mp next'
      exact split_before distinct same
    · exact absurd (left.symm.trans right) (by decide)
  · rcases place' with ⟨left, _⟩ | ⟨_, last', _⟩
    · exact absurd (left.symm.trans right) (by decide)
    · obtain ⟨us, rfl⟩ := List.getLast?_eq_some_iff.mp last
      obtain ⟨vs, rfl⟩ := List.getLast?_eq_some_iff.mp last'
      simp only [List.append_assoc, List.singleton_append] at distinct same
      obtain ⟨rfl, rest⟩ := split_before distinct same
      exact ⟨rfl, (List.cons.inj rest).2⟩

/-- There is a tree with the new node. -/
theorem exists_grafted (tree : SetHeader m h t)
    (apart : (x :: h :: t.list).Pairwise fun x y => Apart (links x) (links y))
    (some : x ≠ 0#64) (order : t.list = xs ++ ys) :
    ∃ (heap : Memory) (t' : Shape), Changes ((x :: h :: t.list).map links) m heap ∧
      SetHeader heap h t' ∧ t'.list = xs ++ x :: ys := by
  obtain ⟨away, inner⟩ := List.pairwise_cons.mp apart
  obtain ⟨far, inner⟩ := List.pairwise_cons.mp inner
  rw [order] at inner far away
  obtain ⟨left, right, across⟩ := List.pairwise_append.mp inner
  have nonzero := tree.tree.nonzero
  rw [order] at nonzero
  have pairs : (h :: (xs ++ x :: ys)).Pairwise fun x y => Apart (links x) (links y) := by
    refine List.pairwise_cons.mpr ⟨fun y mem => ?_, List.pairwise_append.mpr
      ⟨left, List.pairwise_cons.mpr ⟨fun y mem => ?_, right⟩, fun y mem z own => ?_⟩⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact far y (List.mem_append_left _ mem)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact (away _ (.head _)).symm
        · exact far y (List.mem_append_right _ mem)
    · exact away y (List.mem_cons_of_mem _ (List.mem_append_right _ mem))
    · rcases List.mem_cons.mp own with rfl | own
      · exact (away y (List.mem_cons_of_mem _ (List.mem_append_left _ mem))).symm
      · exact across y mem z own
  have all : ∀ z ∈ xs ++ x :: ys, z ≠ 0 := by
    intro y mem
    rcases List.mem_append.mp mem with mem | mem
    · exact nonzero y (List.mem_append_left _ mem)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact some
      · exact nonzero y (List.mem_append_right _ mem)
  obtain ⟨heap, t', changes, header, list⟩ := exists_header m h (xs ++ x :: ys) pairs all
  refine ⟨heap, t', changes.mono fun q mem => ?_, header, list⟩
  rw [order]
  simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at mem ⊢
  tauto

/-- Every admitted call has a reply. -/
theorem treeLibrary_live (p : Permissions) (s : State) (ready : (treeLibrary p).ready s) :
    ∃ t, (treeLibrary p).reply s t := by
  rcases ready.2 with ⟨at_, h, t, xs, ys, x, step⟩ | ⟨at_, t, xs, ys, step⟩
  · refine ⟨⟨s.regs 1, fun k => if k = 10 then x else s.regs k, s.mem⟩,
      ⟨rfl, rfl, fun k mem => ite_eq_right ?_⟩, fun _ => ⟨.refl, fun h' t' xs' ys' x' other => ?_⟩,
      fun other => absurd (at_.symm.trans other) (by decide)⟩
    · rintro rfl
      exact absurd mem (by decide)
    · exact before_unique step.tree other.tree (List.pairwise_cons.mp step.own.apart).2
        (List.pairwise_cons.mp other.own.apart).2 step.order other.order
  · obtain ⟨heap, t', changes, header, list⟩ :=
      exists_grafted step.tree step.own.apart step.nonzero step.order
    refine ⟨⟨s.regs 1, s.regs, heap⟩, ⟨rfl, rfl, fun _ _ => rfl⟩,
      fun other => absurd (at_.symm.trans other) (by decide), fun _ t2 xs2 ys2 other => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := GraftPlace.unique step.place other.place step.tree other.tree
      (List.pairwise_cons.mp (List.pairwise_cons.mp step.own.apart).2).2 step.order other.order
    exact ⟨changes.mono fun _ mem => List.mem_append_right _ mem, t', header, list⟩

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
