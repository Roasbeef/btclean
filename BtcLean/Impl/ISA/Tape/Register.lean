import BtcLean.Impl.ISA.Tape.Fold
import BtcLean.Impl.ISA.Tape.Log
import BtcLean.Impl.ISA.Tape.Part
import Std.Tactic.BVDecide

/-!
  # Symbolic contents of a register

  A register holds a word of the log, an address or something unknown.
-/

namespace BtcLean.Impl.ISA.Tape

/-- The contents of a 64-bit register. -/
inductive Content where
  /-- Nothing is known. -/
  | top
  /-- An offset from a base address. -/
  | addr (base offset : Nat)
  /-- A word of the log. -/
  | word (i : Nat)
  /-- Only the low four bytes are known. The code copies a flag together with the bytes after it. -/
  | low (x : Operand)
  deriving Repr, Inhabited, DecidableEq, Lean.ToExpr

end BtcLean.Impl.ISA.Tape
