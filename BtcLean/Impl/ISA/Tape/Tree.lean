import BtcLean.Impl.ISA.Reflect.Force

/-!
  # Search trees that grow during a computation

  The entries are proofs about the same values, so it does not matter which entry a search finds.
  The tree has no balance. The keys are mixed numbers, so it stays flat in practice.

  Checked claims:
  * If all entries have a property, a search finds an entry with this property, and the tree
    keeps the property when it gets a new entry that has it.
-/

namespace BtcLean.Impl.ISA.Tape

/-- A search tree with keys. -/
inductive Tree (α : Type) where
  /-- No entry. -/
  | nil
  /-- An entry between two subtrees. -/
  | node (key : Nat) (entry : α) (left right : Tree α)
  deriving Repr, Inhabited

namespace Tree

variable {α : Type} {P Q : α → Prop} {t : Tree α} {k : Nat} {x : α}

/-- An entry with this key. -/
def find (k : Nat) : Tree α → Option α
  | nil => none
  | node key x left right => match k.beq key with
    | true => some x
    | false => match Nat.blt k key with
      | true => find k left
      | false => find k right

/-- Add an entry. -/
def insert (k : Nat) (x : α) : Tree α → Tree α
  | nil => node k x nil nil
  | node key y left right => match Nat.blt k key with
    | true => node key y (insert k x left) right
    | false => node key y left (insert k x right)

/-- All entries have a property. -/
def Every (P : α → Prop) : Tree α → Prop
  | nil => True
  | node _ x left right => P x ∧ Every P left ∧ Every P right

/-- A search finds an entry with the property. -/
theorem Every.find (h : t.Every P) (eq : t.find k = some x) : P x := by
  induction t with
  | nil => contradiction
  | node key y left right ih ih' =>
    unfold Tree.find at eq
    split at eq
    · cases eq
      exact h.1
    · split at eq
      · exact ih h.2.1 eq
      · exact ih' h.2.2 eq

/-- A new entry with the property. -/
theorem Every.insert (h : t.Every P) (new : P x) : (t.insert k x).Every P := by
  induction t with
  | nil => exact ⟨new, trivial, trivial⟩
  | node key y left right ih ih' =>
    unfold Tree.insert
    split
    · exact ⟨h.1, ih h.2.1, h.2.2⟩
    · exact ⟨h.1, h.2.1, ih' h.2.2⟩

/-- A weaker property. -/
theorem Every.mono (h : t.Every P) (weak : ∀ x, P x → Q x) : t.Every Q := by
  induction t with
  | nil => trivial
  | node key y left right ih ih' => exact ⟨weak _ h.1, ih h.2.1, ih' h.2.2⟩

end Tree

/-- Mix the bits of a small number, so that a tree with consecutive numbers stays flat. -/
def scramble (n : Nat) : Nat := n * 40503 % 65536

end BtcLean.Impl.ISA.Tape
