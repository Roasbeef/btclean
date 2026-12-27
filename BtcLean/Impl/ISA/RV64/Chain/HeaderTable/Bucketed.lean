import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Chained
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Tauto

/-!
  # The groups of nodes in a hash table

  The nodes of one bucket stand next to each other in the list of all nodes. So
  the list is a list of groups. The array has a word for each bucket. It is the
  address of the word that leads to the first node of the group.

  Checked claims:
  * `Bucketed.front`: a new group in front of the others.
  * `Bucketed.into`: a new node at the start of a group.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The groups of nodes with the number of their bucket. -/
abbrev Groups := List (Nat × List Word)

/-- All nodes in the order of the list. -/
def Groups.nodes (gs : Groups) : List Word := gs.flatMap Prod.snd

/-- The buckets that are not empty. -/
def Groups.used (gs : Groups) : List Nat := gs.map Prod.fst

/-- The array `word` leads to the groups `gs`. The word at `l` leads to the first node, and
`slot` gives the bucket of a node. -/
def Bucketed (word : Nat → Word) (slot : Word → Nat) : Word → Groups → Prop
  | _, [] => True
  | l, (i, g) :: gs => word i = l ∧ g ≠ [] ∧ (∀ x ∈ g, slot x = i) ∧
      Bucketed word slot (g.getLastD l) gs

variable {word word' : Nat → Word} {slot : Word → Nat} {gs hs : Groups} {g : List Word}
  {l x y : Word} {i : Nat}

/-- The groups depend only on the words of their buckets. -/
theorem Bucketed.congr (h : Bucketed word slot l gs) (same : ∀ i ∈ gs.used, word' i = word i) :
    Bucketed word' slot l gs := by
  induction gs generalizing l with
  | nil => trivial
  | cons e gs ih =>
    obtain ⟨i, g⟩ := e
    obtain ⟨first, some, all, rest⟩ := h
    exact ⟨(same i (.head _)).trans first, some, all, ih rest fun j mem => same j (.tail _ mem)⟩

/-- A new group in front of the others. -/
theorem Bucketed.front (h : Bucketed word slot l gs) (nodup : gs.used.Nodup)
    (new : slot x ∉ gs.used) (here : word' (slot x) = l)
    (head : ∀ i ∈ gs.used.head?, word' i = x)
    (same : ∀ i ∈ gs.used.tail, word' i = word i) :
    Bucketed word' slot l ((slot x, [x]) :: gs) := by
  refine ⟨here, List.cons_ne_nil _ _, by simp, ?_⟩
  cases gs with
  | nil => trivial
  | cons e gs =>
    obtain ⟨i, g⟩ := e
    obtain ⟨first, some, all, rest⟩ := h
    refine ⟨head i (by simp [Groups.used]), some, all, ?_⟩
    have last (a b : Word) : g.getLastD a = g.getLastD b := by
      cases g with
      | nil => exact absurd rfl some
      | cons z g => rw [List.getLastD_cons, List.getLastD_cons]
    rw [last _ l]
    exact rest.congr same

/-- A new node at the start of a group. -/
theorem Bucketed.into (h : Bucketed word slot l (hs ++ (slot x, g) :: gs)) (some : g ≠ []) :
    Bucketed word slot l (hs ++ (slot x, x :: g) :: gs) := by
  induction hs generalizing l with
  | nil =>
    obtain ⟨first, _, all, rest⟩ := h
    refine ⟨first, List.cons_ne_nil _ _, by simpa using all, ?_⟩
    cases g with
    | nil => exact absurd rfl some
    | cons z g => simpa using rest
  | cons e hs ih =>
    obtain ⟨i, f⟩ := e
    obtain ⟨first, some, all, rest⟩ := h
    exact ⟨first, some, all, ih rest⟩

/-- The last node of two lists. -/
theorem last_append (xs ys : List Word) (l : Word) :
    (xs ++ ys).getLastD l = ys.getLastD (xs.getLastD l) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, List.getLastD_cons, List.getLastD_cons, ih]

/-- The nodes of the groups in front end with the word of the next group. -/
theorem Bucketed.first (h : Bucketed word slot l (hs ++ (i, g) :: gs)) :
    word i = (Groups.nodes hs).getLastD l ∧ g ≠ [] ∧ ∀ x ∈ g, slot x = i := by
  induction hs generalizing l with
  | nil => exact ⟨h.1, h.2.1, h.2.2.1⟩
  | cons e hs ih =>
    obtain ⟨j, f⟩ := e
    obtain ⟨first, some, all, rest⟩ := h
    obtain ⟨value, more⟩ := ih rest
    refine ⟨value.trans ?_, more⟩
    rw [Groups.nodes, Groups.nodes, List.flatMap_cons, last_append]

/-- The nodes of a group belong to its bucket. -/
theorem Bucketed.all (h : Bucketed word slot l gs) : ∀ e ∈ gs, ∀ x ∈ e.2, slot x = e.1 := by
  induction gs generalizing l with
  | nil => simp
  | cons e gs ih =>
    intro f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.2.2.1
    · exact ih h.2.2.2 f mem

/-- Each node belongs to a bucket that is in use. -/
theorem Bucketed.mem (h : Bucketed word slot l gs) (mem : x ∈ gs.nodes) : slot x ∈ gs.used := by
  induction gs generalizing l with
  | nil => simp [Groups.nodes] at mem
  | cons e gs ih =>
    obtain ⟨i, g⟩ := e
    obtain ⟨first, some, all, rest⟩ := h
    simp only [Groups.nodes, List.flatMap_cons, List.mem_append] at mem
    rcases mem with mem | mem
    · rw [all x mem]
      exact .head _
    · exact .tail _ (ih rest mem)

end BtcLean.Impl.ISA.RV64.Chain
