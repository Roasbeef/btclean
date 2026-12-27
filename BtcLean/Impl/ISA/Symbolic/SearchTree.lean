import Lean.Elab.Deriving.ToExpr

/-!
  # Search for a definition by its key

  The tree only suggests a name. The user of a suggestion compares the stored
  definition, so nothing has to be proved about the search.
-/

namespace BtcLean.Impl.ISA.Symbolic

/-- A binary search tree from keys to names. -/
inductive SearchTree where
  /-- No entry. -/
  | nil
  /-- An entry between two subtrees. -/
  | node (key name : Nat) (left right : SearchTree)
  deriving Repr, Inhabited, Lean.ToExpr

/-- The name stored for a key, or 0. -/
def SearchTree.find (k : Nat) : SearchTree → Nat
  | nil => 0
  | node key name left right => match k.beq key with
    | true => name
    | false => match Nat.blt k key with
      | true => left.find k
      | false => right.find k

end BtcLean.Impl.ISA.Symbolic
