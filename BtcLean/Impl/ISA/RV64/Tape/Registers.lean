import BtcLean.Impl.ISA.Tape.Storage

/-!
  # Symbolic state of the RV64 machine

  The address of the next instruction, the registers and the memory of a run.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.ISA.Tape

/-- The program counter, the registers and the memory of a run. -/
structure View where
  /-- The address of the next instruction. -/
  pc : Nat
  /-- The integer registers by number. The entry for register 0 is not used. -/
  regs : List Content
  /-- The slots of each memory range. -/
  slots : Slots
  deriving Repr, Inhabited, Lean.ToExpr

end BtcLean.Impl.ISA.RV64.Tape
