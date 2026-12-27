import BtcLean.Impl.ISA.Symbolic.Definition

/-!
  # Definitions by name

  The bits of a name select its place in a binary tree. A name outside the
  tree is free.
-/

namespace BtcLean.Impl.ISA.Symbolic

/-- A map from names to definitions. -/
inductive IndexTree where
  /-- Every name is free. -/
  | nil
  /-- Name 0 at the root. The odd names are on the left and the other even
  names are on the right. -/
  | node (root : Definition) (left right : IndexTree)
  deriving Repr, Inhabited, Lean.ToExpr

/-- The definition of a name. -/
def IndexTree.get : IndexTree → Nat → Definition
  | nil, _ => .input
  | node root left right, name => match name with
    | 0 => root
    | rest + 1 => match (rest % 2).beq 0 with
      | true => left.get (rest / 2)
      | false => right.get (rest / 2)

end BtcLean.Impl.ISA.Symbolic
