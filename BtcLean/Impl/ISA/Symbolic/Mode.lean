import Lean.Elab.Deriving.ToExpr
import Std.Tactic.BVDecide

/-!
  # The upper half of a 64-bit register

  A 64-bit machine keeps a 32-bit word in the low half of a register. The
  instruction that wrote it determines the high half.

  Checked claims:
  * In each mode the low half of the register is the word.
-/

namespace BtcLean.Impl.ISA.Symbolic

/-- What is known about the high half. -/
inductive Mode where
  /-- Copies of the sign bit of the word. -/
  | signed
  /-- Zeros. -/
  | zero
  /-- Nothing. -/
  | loose
  deriving Repr, Inhabited, Lean.ToExpr

namespace Mode

/-- A register with a given word in its low half. -/
def Holds (x : BitVec 32) (w : BitVec 64) : Mode → Prop
  | signed => w = x.signExtend 64
  | zero => w = x.setWidth 64
  | loose => w.truncate 32 = x

/-- In each mode the low half of the register is the word. -/
theorem Holds.low {m : Mode} {x : BitVec 32} {w : BitVec 64} (h : m.Holds x w) :
    w.truncate 32 = x := by
  cases m with
  | signed =>
    rw [h]
    bv_decide
  | zero =>
    rw [h]
    bv_decide
  | loose => exact h

/-- The mode of a result that keeps the mode of both operands. -/
def meet : Mode → Mode → Mode
  | signed, signed => signed
  | zero, zero => zero
  | _, _ => loose

/-- Compare two modes. -/
def beq : Mode → Mode → Bool
  | signed, signed => true
  | zero, zero => true
  | loose, loose => true
  | _, _ => false

/-- Modes that compare equal are equal. -/
theorem eq_of_beq {a b : Mode} (h : beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

end Mode

end BtcLean.Impl.ISA.Symbolic
