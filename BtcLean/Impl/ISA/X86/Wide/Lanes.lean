import Lean.Elab.Deriving.ToExpr

/-!
  # Operations on the lanes of a 128-bit register

  These are the integer operations of SSE2 that the linked code uses. The
  floating-point encodings of the bitwise operations have the same effect.
-/

namespace BtcLean.Impl.ISA.X86.Wide

/-- An operation on two 128-bit values. The first one is the destination. -/
inductive Lanes where
  | and
  | andNot
  | or
  | xor
  /-- Addition in lanes of 32 bits. -/
  | addD
  /-- Addition in lanes of 64 bits. -/
  | addQ
  /-- Subtraction in lanes of 32 bits. -/
  | subD
  /-- Subtraction in lanes of 64 bits. -/
  | subQ
  /-- All bits of a lane of 32 bits are set if the two lanes are equal. -/
  | equalD
  /-- Interleave the lanes of 32 bits of the two low halves. -/
  | lowD
  /-- Interleave the lanes of 32 bits of the two high halves. -/
  | highD
  /-- Join the two low halves. -/
  | lowQ
  /-- Join the two high halves. -/
  | highQ
  deriving DecidableEq, Repr, Lean.ToExpr

end BtcLean.Impl.ISA.X86.Wide
