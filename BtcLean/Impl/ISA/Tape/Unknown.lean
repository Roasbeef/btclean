import BtcLean.Impl.ISA.Tape.Num

/-!
  # An unknown of the polynomials

  The analysis keeps the bounds and the definition of each unknown in one entry.
-/

namespace BtcLean.Impl.ISA.Tape

/-- An unknown with its bounds and its definition. -/
structure Atom where
  /-- The number of the unknown. -/
  number : Nat
  /-- A lower bound. -/
  low : Int
  /-- An upper bound. -/
  high : Int
  /-- The exponent of the divisor. -/
  shift : Nat
  /-- The dividend. It is empty if the unknown has no definition. -/
  terms : Terms
  deriving Repr, Inhabited

end BtcLean.Impl.ISA.Tape
