import BtcLean.Impl.ISA.X86.Instruction

/-!
  # Condition codes read by the linked functions

  Record the operands of CMP or SUB and interpret only the observed predicates.
  BT provides carry alone. An instruction that would read an untracked flag
  fails execution. This avoids giving a defined value to an undefined flag.
-/

namespace BtcLean.Impl.ISA.X86

/-- The tracked condition-code information after the last flag writer. -/
inductive Flags where
  | unknown
  | compare (wide : Bool) (left right : BitVec 64)
  | logic (wide : Bool) (value : BitVec 64)
  | bit (carry : Bool)

/-- A 32-bit register write clears the upper half. A 64-bit write retains all bits. -/
def resize (wide : Bool) (x : BitVec 64) : BitVec 64 :=
  if wide then x else (x.truncate 32).zeroExtend 64

/-- Interpret a machine operand as a signed integer at its encoded width. -/
def signedValue (wide : Bool) (x : BitVec 64) : Int :=
  if wide then x.toInt else (x.truncate 32).toInt

/-- Carry records an unsigned borrow, a bit selected by BT, or zero after
a logical operation. Other carry values are untracked. -/
def Flags.below : Flags → Option Bool
  | .compare wide a b => some (decide ((resize wide a).toNat < (resize wide b).toNat))
  | .logic .. => some false
  | .bit c => some c
  | .unknown => none

/-- The zero flag is determined by the result at the encoded operand width. -/
def Flags.zero : Flags → Option Bool
  | .compare wide a b => some (resize wide a == resize wide b)
  | .logic wide x => some (resize wide x == 0)
  | _ => none

/-- Evaluate the observed signed and unsigned branch predicates from the
operands of the last tracked flag writer. A missing predicate stops the step. -/
def Flags.test (f : Flags) (cc : Nat) : Option Bool :=
  match cc with
  | 2 => f.below
  | 3 => f.below.map (!·)
  | 4 => f.zero
  | 5 => f.zero.map (!·)
  | 6 => do return (← f.below) || (← f.zero)
  | 7 => do return !((← f.below) || (← f.zero))
  | 8 =>
    -- JS tests the sign bit of the width-limited result even on overflow.
    match f with
    | .compare w a b => some (decide (signedValue w (a - b) < 0))
    | .logic w x => some (decide (signedValue w x < 0))
    | _ => none
  | _ => do
    let (left, right) ← match f with
      | .compare w a b => some (signedValue w a, signedValue w b)
      | .logic w x => some (signedValue w x, 0)
      | _ => none
    match cc with
    | 12 => some (decide (left < right))
    | 13 => some (decide (right ≤ left))
    | 14 => some (decide (left ≤ right))
    | 15 => some (decide (right < left))
    | _ => none

-- At signed overflow JS and JL can disagree. BT leaves the sign undefined.
example : (Flags.compare false 0x80000000 1).test 8 = some false ∧
    (Flags.compare false 0x80000000 1).test 12 = some true ∧
    (Flags.logic false 0x80000000).test 8 = some true ∧
    (Flags.bit true).test 8 = none := by decide

end BtcLean.Impl.ISA.X86
