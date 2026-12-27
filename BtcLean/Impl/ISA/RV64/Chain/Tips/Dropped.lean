import BtcLean.Impl.ISA.RV64.Chain.Shape

/-!
  # A set of candidate tips without one entry

  Checked claims:
  * `Dropped.mem`: the smaller set has all nodes with other entries.
  * `Dropped.sub`: its nodes are in the same order as before.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The tree `t'` has the nodes of `t` without the node that holds the entry `k`. The program has
returned the blocks `gone`. -/
def Dropped (t : Shape) (key : Word → Word) (k : Word) (t' : Shape) (gone : List (Word × Nat)) :
    Prop :=
  (∀ x ∈ t.list, key x ≠ k) ∧ t'.list = t.list ∧ gone = [] ∨
    ∃ xs x ys, t.list = xs ++ x :: ys ∧ key x = k ∧ (∀ y ∈ xs ++ ys, key y ≠ k) ∧
      t'.list = xs ++ ys ∧ gone = [(x, 40)]

variable {t t' : Shape} {key : Word → Word} {k : Word} {gone : List (Word × Nat)}

/-- The smaller set has all nodes with other entries. -/
theorem Dropped.mem (h : Dropped t key k t' gone) (y : Word) :
    y ∈ t'.list ↔ y ∈ t.list ∧ key y ≠ k := by
  rcases h with ⟨none, same, _⟩ | ⟨xs, x, ys, order, here, others, order', _⟩
  · rw [same]
    exact ⟨fun mem => ⟨mem, none y mem⟩, And.left⟩
  · rw [order', order]
    constructor
    · intro mem
      refine ⟨?_, others y mem⟩
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      tauto
    · rintro ⟨mem, ne⟩
      have : y ≠ x := fun same => ne (same ▸ here)
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      tauto

/-- Its nodes are in the same order as before. -/
theorem Dropped.sub (h : Dropped t key k t' gone) : t'.list.Sublist t.list := by
  rcases h with ⟨_, same, _⟩ | ⟨xs, x, ys, order, _, _, order', _⟩
  · rw [same]
  · rw [order', order]
    exact List.Sublist.append_left (List.sublist_cons_self x ys) xs

end BtcLean.Impl.ISA.RV64.Chain
