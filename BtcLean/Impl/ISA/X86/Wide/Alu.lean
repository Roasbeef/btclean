import Lean.Elab.Deriving.ToExpr

/-!
  # The eight two-operand operations of the x86-64 opcode map

  Bits 3 to 5 of the opcode, or the group field of the immediate forms, select
  the operation. The order here is the order of the encoding.
-/

namespace BtcLean.Impl.ISA.X86.Wide

/-- A two-operand operation. `cmp` is `sub` without a result. -/
inductive Alu where
  | add
  | or
  | adc
  | sbb
  | and
  | sub
  | xor
  | cmp
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The operation with the given number in the encoding. -/
def Alu.of : Nat → Alu
  | 0 => .add
  | 1 => .or
  | 2 => .adc
  | 3 => .sbb
  | 4 => .and
  | 5 => .sub
  | 6 => .xor
  | _ => .cmp

end BtcLean.Impl.ISA.X86.Wide
