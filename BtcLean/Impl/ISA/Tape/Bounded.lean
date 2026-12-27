import BtcLean.Impl.ISA.Tape.Terms

/-!
  # A polynomial with bounds

  The analysis describes an integer by a polynomial and two bounds.
-/

namespace BtcLean.Impl.ISA.Tape

/-- A description of an integer. -/
structure Num where
  /-- A polynomial with its value. -/
  terms : Terms
  /-- A lower bound. -/
  low : Int
  /-- An upper bound. -/
  high : Int
  deriving Repr, Inhabited

end BtcLean.Impl.ISA.Tape
