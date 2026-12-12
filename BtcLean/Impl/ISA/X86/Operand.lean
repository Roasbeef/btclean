import Lean.Elab.Deriving.ToExpr

/-!
  # Long-mode data operands

  The fragment addresses memory with a 64-bit base, a scaled index
  and a signed displacement. The FS override adds the thread's segment base.
  RIP-relative operands use the address following the full instruction.
-/

namespace BtcLean.Impl.ISA.X86

/-- A register number, an extended immediate, or a ModRM memory operand.
Register numbers use the hardware encoding, with REX extensions applied. -/
inductive Operand where
  | reg (index : Nat)
  | imm (value : BitVec 64)
  | rip (disp : BitVec 64)
  | mem (fs : Bool) (base index : Option Nat) (shift : Nat) (displacement : BitVec 64)
  deriving DecidableEq, Repr, Lean.ToExpr

end BtcLean.Impl.ISA.X86
