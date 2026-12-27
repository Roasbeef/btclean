import BtcLean.Impl.ISA.RV64.Chain.CoreModel.TreeBefore
import BtcLean.Impl.ISA.RV64.Chain.CoreModel.TreeMade

/-!
  # The contract of the tree functions has an answer

  Checked claims:
  * `treeLibrary_live`: every call that meets the conditions of `treeLibrary` has a reply that
    the contract allows.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry heapScratch)
open Wide

variable {p : Permissions} {s : State} {t t' : Shape} {xs ys xs' ys' l : List Word}
  {h a b c x : Word}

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

/-- The state determines the tree and the place of the new node. -/
theorem Grafting.unique (one : Grafting p s t xs ys) (two : Grafting p s t' xs' ys') :
    t = t' ∧ xs = xs' ∧ ys = ys' := by
  obtain rfl := Planted.unique one.tree.tree two.tree.tree
  refine ⟨rfl, ?_⟩
  have distinct := nodup (List.pairwise_cons.mp (List.pairwise_cons.mp one.own.apart).2).2
  have same := one.order.symm.trans two.order
  rw [one.order] at distinct
  have empty (h : t = .leaf) : xs = xs' ∧ ys = ys' := by
    have a := one.order
    have b := two.order
    rw [h, Shape.list] at a b
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp a.symm
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp b.symm
    exact ⟨rfl, rfl⟩
  rcases one.place with ⟨left, leaf | ⟨next, _⟩⟩ | ⟨right, last, _⟩
  · exact empty leaf.1
  · rcases two.place with ⟨_, leaf | ⟨next', _⟩⟩ | ⟨right, _⟩
    · exact empty leaf.1
    · obtain ⟨us, rfl⟩ := List.head?_eq_some_iff.mp next
      obtain ⟨vs, rfl⟩ := List.head?_eq_some_iff.mp next'
      exact split_before distinct same
    · exact absurd (left.symm.trans right) (by decide)
  · rcases two.place with ⟨left, _⟩ | ⟨_, last', _⟩
    · exact absurd (left.symm.trans right) (by decide)
    · obtain ⟨us, rfl⟩ := List.getLast?_eq_some_iff.mp last
      obtain ⟨vs, rfl⟩ := List.getLast?_eq_some_iff.mp last'
      simp only [List.append_assoc, List.singleton_append] at distinct same
      obtain ⟨rfl, rest⟩ := split_before distinct same
      exact ⟨rfl, (List.cons.inj rest).2⟩

/-- Every admitted call has a reply. -/
theorem treeLibrary_live (p : Permissions) (s : State) (ready : (treeLibrary p).ready s) :
    ∃ t, (treeLibrary p).reply s t := by
  rcases ready.2 with ⟨at_, h, t, xs, ys, x, step⟩ | ⟨at_, t, xs, ys, step⟩
  · refine ⟨⟨s.regs 1, fun k => if k = 10 then x else s.regs k, s.mem⟩,
      ⟨rfl, rfl, fun k mem => ite_eq_right ?_⟩, fun _ => ⟨.refl, fun h' t' xs' ys' x' other => ?_⟩,
      fun other => absurd (at_.symm.trans other) (by decide)⟩
    · rintro rfl
      exact absurd mem (by decide)
    · exact Before.unique
        (Planted.before step.tree.tree (nodup (List.pairwise_cons.mp step.own.apart).2) step.order)
        (Planted.before other.tree.tree (nodup (List.pairwise_cons.mp other.own.apart).2)
          other.order)
  · obtain ⟨away, inner⟩ := List.pairwise_cons.mp step.own.apart
    obtain ⟨far, inner⟩ := List.pairwise_cons.mp inner
    rw [step.order] at inner far away
    obtain ⟨left, right, across⟩ := List.pairwise_append.mp inner
    have nonzero := step.tree.tree.nonzero
    rw [step.order] at nonzero
    have pairs : (s.regs 13 :: (xs ++ s.regs 11 :: ys)).Pairwise
        fun x y => Apart (links x) (links y) := by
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
    have some : ∀ x ∈ xs ++ s.regs 11 :: ys, x ≠ 0 := by
      intro y mem
      rcases List.mem_append.mp mem with mem | mem
      · exact nonzero y (List.mem_append_left _ mem)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact step.nonzero
        · exact nonzero y (List.mem_append_right _ mem)
    obtain ⟨heap, t', changes, header, list⟩ := exists_header s.mem (s.regs 13)
      (xs ++ s.regs 11 :: ys) pairs some
    refine ⟨⟨s.regs 1, s.regs, heap⟩, ⟨rfl, rfl, fun _ _ => rfl⟩,
      fun other => absurd (at_.symm.trans other) (by decide), fun _ t2 xs2 ys2 other => ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := Grafting.unique step other
    refine ⟨changes.mono fun q mem => List.mem_append_right _ ?_, t', header, list⟩
    rw [step.order]
    simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at mem ⊢
    tauto

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
