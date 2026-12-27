import BtcLean.Impl.ISA.Reflect.Force
import Mathlib.Data.Int.Order.Basic

/-!
  # Integers for the kernel

  Checked claims:
  * The comparisons decide equality and order.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.ISA.Reflect (forceNat forceNat_eq)

/-- Evaluate an integer. -/
def forceInt {α : Type} (z : Int) (k : Int → α) : α := match z with
  | .ofNat n => forceNat n fun n => k (.ofNat n)
  | .negSucc n => forceNat n fun n => k (.negSucc n)

/-- Evaluation does not change the result. -/
theorem forceInt_eq {α : Type} (z : Int) (k : Int → α) : forceInt z k = k z := by
  cases z <;> rw [forceInt, forceNat_eq]

/-- Compare two integers. -/
def same : Int → Int → Bool
  | .ofNat m, .ofNat n => m.beq n
  | .negSucc m, .negSucc n => m.beq n
  | _, _ => false

/-- The first integer is not greater than the second. -/
def atMost : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc m, .negSucc n => Nat.ble n m

variable {x y : Int}

/-- Integers that compare equal are equal. -/
theorem eq_of_same (h : same x y = true) : x = y := by
  unfold same at h
  split at h <;> try contradiction
  all_goals rw [Nat.eq_of_beq_eq_true h]

/-- The comparison decides the order. -/
theorem le_of_atMost (h : atMost x y = true) : x ≤ y := by
  unfold atMost at h
  split at h
  · exact Int.ofNat_le.mpr (Nat.ble_eq.mp h)
  · exact le_trans (Int.negSucc_lt_zero _).le (Int.natCast_nonneg _)
  · contradiction
  · have := Nat.ble_eq.mp h
    omega

/-- The comparison decides the order. -/
theorem le_of_not_atMost (h : atMost x y = false) : y ≤ x := by
  unfold atMost at h
  split at h
  · have := mt Nat.ble_eq.mpr (Bool.eq_false_iff.mp h)
    exact Int.ofNat_le.mpr (by omega)
  · contradiction
  · exact le_trans (Int.negSucc_lt_zero _).le (Int.natCast_nonneg _)
  · have := mt Nat.ble_eq.mpr (Bool.eq_false_iff.mp h)
    omega

end BtcLean.Impl.ISA.Tape
