import Lean

/-!
  # Addresses in the search for region facts

  The search splits an address into a base and a distance.
-/

namespace BtcLean.Impl.ISA.Symbolic

open Lean

/-- An address with its base and its distance from it. -/
structure Address where
  /-- The base. -/
  base : Expr
  /-- The distance. -/
  off : Expr
  /-- The distance as a number if it is a literal. -/
  lit : Option Nat
  /-- The address. -/
  whole : Expr
  /-- `At base off whole`. -/
  proof : Expr

end BtcLean.Impl.ISA.Symbolic
