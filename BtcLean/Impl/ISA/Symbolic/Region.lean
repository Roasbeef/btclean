import BtcLean.Impl.ISA.Symbolic.Address

/-!
  # Regions in the search for region facts

  The search reads the start and the size of a region from its expression.
-/

namespace BtcLean.Impl.ISA.Symbolic

open Lean

/-- A region given by its start and its size. -/
structure Region where
  /-- The start. -/
  start : Address
  /-- The size. -/
  size : Expr
  /-- The size as a number if it is a literal. -/
  lit : Option Nat
  /-- The pair. -/
  whole : Expr

end BtcLean.Impl.ISA.Symbolic
