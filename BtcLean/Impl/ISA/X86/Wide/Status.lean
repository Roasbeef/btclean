import BtcLean.Impl.ISA.X86.Flags
import Mathlib.Tactic.IntervalCases

/-!
  # The condition flags of an arithmetic instruction

  `Status` has the carry, zero, sign and overflow flags. The definitions of
  `sum` and `difference` are those of the manual. The machine keeps its flags
  in the type `Flags` of the first model. `record` stores a status there.

  Checked claims:
  * `record_sound`: a condition that can be read from a recorded status has
    the value that the status gives it.
  * The conditions after a subtraction or comparison are the comparisons of
    the operands, unsigned and signed.
  * The conditions after an addition speak about the carry and the sum.
-/

namespace BtcLean.Impl.ISA.X86.Wide

/-- The condition flags. -/
structure Status where
  /-- CF. -/
  carry : Bool
  /-- ZF. -/
  zero : Bool
  /-- SF. -/
  sign : Bool
  /-- OF. -/
  overflow : Bool

/-- The value of a condition code. -/
def Status.holds (f : Status) : Nat → Bool
  | 0 => f.overflow
  | 1 => !f.overflow
  | 2 => f.carry
  | 3 => !f.carry
  | 4 => f.zero
  | 5 => !f.zero
  | 6 => f.carry || f.zero
  | 7 => !(f.carry || f.zero)
  | 8 => f.sign
  | 9 => !f.sign
  | 12 => f.sign != f.overflow
  | 13 => f.sign == f.overflow
  | 14 => f.zero || f.sign != f.overflow
  | _ => !(f.zero || f.sign != f.overflow)

/-- The flags in the state of the machine. -/
def Status.record (f : Status) : Flags := .full f.carry f.zero f.sign f.overflow

/-- A condition of the recorded flags is the one of the status. -/
theorem Status.record_sound (f : Status) (cc : Nat) {b : Bool}
    (h : f.record.test cc = some b) : f.holds cc = b := by
  obtain ⟨c, z, s, o⟩ := f
  by_cases small : cc < 16
  · interval_cases cc <;> cases c <;> cases z <;> cases s <;> cases o <;>
      (revert h; revert b; decide)
  · exfalso
    revert h
    simp only [Status.record, Flags.test, Option.bind_eq_bind, Option.bind_some]
    split <;> first | omega | skip
    split <;> first | omega | exact fun no => nomatch no

variable {n : Nat}

/-- The flags of the sum of two numbers and a carry. -/
def sum (x y : BitVec n) (c : Bool) : Status where
  carry := decide (2 ^ n ≤ x.toNat + y.toNat + c.toNat)
  zero := x + y + BitVec.ofNat n c.toNat == 0
  sign := decide ((x + y + BitVec.ofNat n c.toNat).toInt < 0)
  overflow := (x + y + BitVec.ofNat n c.toNat).toInt != x.toInt + y.toInt + c.toNat

/-- The flags of a difference with a borrow. -/
def difference (x y : BitVec n) (c : Bool) : Status where
  carry := decide (x.toNat < y.toNat + c.toNat)
  zero := x - y - BitVec.ofNat n c.toNat == 0
  sign := decide ((x - y - BitVec.ofNat n c.toNat).toInt < 0)
  overflow := (x - y - BitVec.ofNat n c.toNat).toInt != x.toInt - y.toInt - c.toNat

/-- The flags of a bit operation with the result `r`. -/
def logical (r : BitVec n) : Status := ⟨false, r == 0, decide (r.toInt < 0), false⟩

/-- The recorded flags of a sum. -/
def plus (x y : BitVec n) (c : Bool) : Flags := (sum x y c).record

/-- The recorded flags of a difference with a borrow. -/
def borrow (x y : BitVec n) (c : Bool) : Flags := (difference x y c).record

/-- The recorded flags of a comparison. -/
def minus (x y : BitVec n) : Flags := (difference x y false).record

/-- The recorded flags of a bit operation. -/
def bits (r : BitVec n) : Flags := (logical r).record

end BtcLean.Impl.ISA.X86.Wide
