import Lean.Elab.Deriving.ToExpr

/-!
  # Shifts and rotations of the x86-64 opcode map

  The group field of the shift opcodes selects the operation. A rotation
  through the carry is supported by one place only.
-/

namespace BtcLean.Impl.ISA.X86.Wide

/-- A shift or a rotation. -/
inductive Turn where
  | rol
  | ror
  | rcl
  | rcr
  | shl
  | shr
  | sar
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The operation with the given number in the encoding. Six is a second
number for `shl` that no assembler emits. -/
def Turn.of : Nat → Option Turn
  | 0 => some .rol
  | 1 => some .ror
  | 2 => some .rcl
  | 3 => some .rcr
  | 4 => some .shl
  | 5 => some .shr
  | 7 => some .sar
  | _ => none

end BtcLean.Impl.ISA.X86.Wide
