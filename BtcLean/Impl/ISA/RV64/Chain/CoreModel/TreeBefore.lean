import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary

/-!
  # The node before another one in a red-black tree

  The contract of `_Rb_tree_decrement` promises the node that comes before a given one in
  each tree that the memory holds. This is possible only if the answer does not depend on
  the tree. The parent pointers give the reason: the links lead from the node to the answer.

  Checked claims:
  * `Planted.before`: the links lead to the node before.
  * `Before.unique`: they lead to one node only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CoreModel

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {m : Memory} {t : Shape} {a q x y z : Word} {xs ys : List Word}

/-- `n` links to the right lead from `z` to a last node. -/
def DescendIn (m : Memory) : Nat → Word → Word → Prop
  | 0, z, x => readLE m (z + 24#64) 8 = 0#64 ∧ z = x
  | n + 1, z, x => readLE m (z + 24#64) 8 ≠ 0#64 ∧ DescendIn m n (readLE m (z + 24#64) 8) x

/-- The links to the right lead from `z` to a last node. -/
def Descend (m : Memory) (z x : Word) : Prop := ∃ n, DescendIn m n z x

/-- The node has no right child. -/
theorem Descend.stop (last : readLE m (z + 24#64) 8 = 0#64) : Descend m z z := ⟨0, last, rfl⟩

/-- The last node is on the right. -/
theorem Descend.go (more : readLE m (z + 24#64) 8 ≠ 0#64)
    (rest : Descend m (readLE m (z + 24#64) 8) x) : Descend m z x :=
  rest.elim fun n rest => ⟨n + 1, more, rest⟩

/-- `n` parent pointers lead from `z` to a node on the left, and the next one leads to the first
node that has it on the right. -/
def ClimbIn (m : Memory) : Nat → Word → Word → Prop
  | 0, z, x => readLE m (readLE m (z + 8#64) 8 + 24#64) 8 = z ∧ readLE m (z + 8#64) 8 = x
  | n + 1, z, x => readLE m (readLE m (z + 8#64) 8 + 24#64) 8 ≠ z ∧
      ClimbIn m n (readLE m (z + 8#64) 8) x

/-- The parent pointers lead from `z` to the first node that has it on the right. -/
def Climb (m : Memory) (z x : Word) : Prop := ∃ n, ClimbIn m n z x

/-- The node is the right child of its parent. -/
theorem Climb.stop (right : readLE m (readLE m (z + 8#64) 8 + 24#64) 8 = z) :
    Climb m z (readLE m (z + 8#64) 8) := ⟨0, right, rfl⟩

/-- The node is not the right child of its parent. -/
theorem Climb.go (left : readLE m (readLE m (z + 8#64) 8 + 24#64) 8 ≠ z)
    (rest : Climb m (readLE m (z + 8#64) 8) x) : Climb m z x :=
  rest.elim fun n rest => ⟨n + 1, left, rest⟩

/-- The links lead from `y` to the node before it. -/
def Before (m : Memory) (y x : Word) : Prop :=
  (readLE m (y + 16#64) 8 ≠ 0#64 ∧ Descend m (readLE m (y + 16#64) 8) x) ∨
    (readLE m (y + 16#64) 8 = 0#64 ∧ Climb m y x)

/-- A last node is unique. -/
theorem Descend.unique (h : Descend m z x) (k : Descend m z y) : x = y := by
  obtain ⟨n, h⟩ := h
  obtain ⟨j, k⟩ := k
  induction n generalizing z j with
  | zero =>
    cases j with
    | zero => exact h.2.symm.trans k.2
    | succ j => exact absurd h.1 k.1
  | succ n ih =>
    cases j with
    | zero => exact absurd k.1 h.1
    | succ j => exact ih h.2 j k.2

/-- The end of the parent pointers is unique. -/
theorem Climb.unique (h : Climb m z x) (k : Climb m z y) : x = y := by
  obtain ⟨n, h⟩ := h
  obtain ⟨j, k⟩ := k
  induction n generalizing z j with
  | zero =>
    cases j with
    | zero => exact h.2.symm.trans k.2
    | succ j => exact absurd h.1 k.1
  | succ n ih =>
    cases j with
    | zero => exact absurd k.1 h.1
    | succ j => exact ih h.2 j k.2

/-- The node before another one does not depend on the tree. -/
theorem Before.unique (h : Before m y x) (k : Before m y z) : x = z := by
  rcases h with ⟨some, one⟩ | ⟨none, one⟩ <;> rcases k with ⟨some', two⟩ | ⟨none', two⟩
  · exact one.unique two
  · exact absurd none' some
  · exact absurd none some'
  · exact one.unique two

/-- The links to the right lead from the first node of a tree to the last one of the set. -/
theorem Planted.descend (h : Planted m t a q) (last : t.list = xs ++ [x]) :
    a ≠ 0#64 ∧ Descend m a x := by
  induction t generalizing a q xs with
  | leaf => simp [Shape.list] at last
  | node red l v r _ hr =>
    obtain ⟨rfl, ne, _, _, _, right⟩ := h
    refine ⟨ne, ?_⟩
    rw [Shape.list] at last
    cases r with
    | leaf =>
      obtain ⟨_, same⟩ := List.append_inj' last rfl
      obtain rfl := List.singleton_inj.mp same
      exact .stop right
    | node red' l' v' r' =>
      obtain ⟨us, u, eq⟩ := (List.eq_nil_or_concat (Shape.node red' l' v' r').list).resolve_left
        (by simp [Shape.list])
      rw [eq, List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at last
      obtain ⟨_, same⟩ := List.append_inj' last rfl
      obtain rfl := List.singleton_inj.mp same
      obtain ⟨more, down⟩ := hr right (eq.trans List.concat_eq_append)
      exact .go more down

/-- The first node of the set has nothing on the left, and the parent pointers lead from it to
the first node of the tree. -/
theorem Planted.climb (h : Planted m t a q) (nodup : t.list.Nodup) (first : t.list = y :: ys) :
    readLE m (y + 16#64) 8 = 0#64 ∧ a ≠ 0#64 ∧ readLE m (a + 8#64) 8 = q ∧
      ∀ x, Climb m a x → Climb m y x := by
  induction t generalizing a q ys with
  | leaf => simp [Shape.list] at first
  | node red l v r hl _ =>
    obtain ⟨rfl, ne, _, parent, left, right⟩ := h
    rw [Shape.list] at first nodup
    cases l with
    | leaf =>
      obtain ⟨rfl, _⟩ := List.cons.inj first
      exact ⟨left, ne, parent, fun _ up => up⟩
    | node red' l' v' r' =>
      obtain ⟨u, us, eq⟩ := List.exists_cons_of_ne_nil
        (show (Shape.node red' l' v' r').list ≠ [] by simp [Shape.list])
      rw [eq, List.cons_append] at first
      obtain ⟨rfl, _⟩ := List.cons.inj first
      obtain ⟨none, some, back, up⟩ := hl left (List.nodup_append.mp nodup).1 eq
      refine ⟨none, ne, parent, fun x rest => up x ?_⟩
      have away : readLE m (a + 24#64) 8 ≠ readLE m (a + 16#64) 8 := by
        intro same
        have inLeft : readLE m (a + 16#64) 8 ∈ (Shape.node red' l' v' r').list := by
          rw [left.1]
          simp [Shape.list]
        cases r with
        | leaf => exact some (same.symm.trans right)
        | node red'' l'' v'' r'' =>
          have inRight : readLE m (a + 24#64) 8 ∈ (Shape.node red'' l'' v'' r'').list := by
            rw [right.1]
            simp [Shape.list]
          exact (List.nodup_append.mp nodup).2.2 _ inLeft _
            (List.mem_cons_of_mem _ (same ▸ inRight)) rfl
      have := Climb.go (m := m) (z := readLE m (a + 16#64) 8) (x := x)
      rw [back] at this
      exact this away rest

/-- The links lead from a node to the one before it. -/
theorem Planted.before (h : Planted m t a q) (nodup : t.list.Nodup)
    (order : t.list = xs ++ x :: y :: ys) : Before m y x := by
  induction t generalizing a q xs ys with
  | leaf => simp [Shape.list] at order
  | node red l v r hl hr =>
    obtain ⟨rfl, ne, _, _, left, right⟩ := h
    rw [Shape.list] at order nodup
    obtain ⟨one, two, _⟩ := List.nodup_append.mp nodup
    have two := (List.nodup_cons.mp two).2
    have after {us : List Word} (rest : r.list = y :: us) : Before m y a := by
      obtain ⟨none, some, back, up⟩ := Planted.climb right two rest
      refine .inr ⟨none, up _ ?_⟩
      have := Climb.stop (m := m) (z := readLE m (a + 24#64) 8)
      rw [back] at this
      exact this rfl
    rcases List.append_eq_append_iff.mp order with ⟨us, eq, rest⟩ | ⟨us, eq, rest⟩
    · match us, rest with
      | [], rest =>
        obtain ⟨same, rest⟩ := List.cons.inj rest
        exact same ▸ after rest
      | u :: us, rest => exact hr right two (List.cons.inj rest).2
    · match us, eq, rest with
      | [], _, rest =>
        obtain ⟨same, rest⟩ := List.cons.inj rest
        exact same ▸ after rest.symm
      | [u], eq, rest =>
        obtain ⟨same, rest⟩ := List.cons.inj rest
        obtain ⟨last, _⟩ := List.cons.inj rest
        rw [last]
        exact .inl (Planted.descend left (same ▸ eq))
      | u :: w :: us, eq, rest =>
        obtain ⟨same, rest⟩ := List.cons.inj rest
        obtain ⟨next, _⟩ := List.cons.inj rest
        exact hl left one (same ▸ next ▸ eq)

end BtcLean.Impl.ISA.RV64.Chain.CoreModel
