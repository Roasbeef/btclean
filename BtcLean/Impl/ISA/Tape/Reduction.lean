import BtcLean.Impl.ISA.Tape.Limbs

/-!
  # The last step of a reduction

  Checked claims:
  * A wide bit vector has the value of a number with limbs.
  * A conditional subtraction of the modulus gives the remainder.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- A number with limbs as a bit vector. -/
def wide (b : Nat) : List Word → BitVec 320
  | [] => 0
  | x :: xs => x.setWidth 320 + (wide b xs <<< b)

set_option exponentiation.threshold 512 in
/-- The bit vector has the value of the number. -/
theorem wide_value {b : Nat} : ∀ {xs : List Word}, limbs b xs < 2 ^ 320 →
    (wide b xs).toNat = limbs b xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [limbs] at h
    have pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
    have small : limbs b xs < 2 ^ 320 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ pos) (by omega)
    rw [wide, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, wide_value small,
      Nat.shiftLeft_eq, Nat.mul_comm, limbs]
    have := x.isLt
    rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 320),
      Nat.mod_eq_of_lt (by omega : 2 ^ b * limbs b xs < 2 ^ 320), Nat.mod_eq_of_lt h]

/-- The remainder after a conditional subtraction. The sum with the complement of the modulus
loses its carry. -/
theorem reduce_once {v r x p M : Nat} (compare : x = if p ≤ v then 1 else 0) (twice : v < 2 * p)
    (le : p ≤ M) (eq : (M : Int) ∣ r - (v + (M - p) * x)) (lt : r < M) : r = v % p := by
  obtain ⟨k, eq⟩ := eq
  split at compare <;> rename_i big <;> subst compare
  · rw [Nat.mod_eq_sub_mod big, Nat.mod_eq_of_lt (by omega)]
    have : k = -1 := by
      push_cast at eq
      have one : (M : Int) * k < 0 := by omega
      have two : (M : Int) * (-2) < M * k := by omega
      have pos : (0 : Int) < M := by omega
      have := (mul_lt_mul_iff_right₀ pos).mp two
      have : k < 0 := by
        by_contra! no
        exact absurd one (not_lt.mpr (mul_nonneg pos.le no))
      omega
    subst this
    push_cast at eq
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    have : k = 0 := by
      push_cast at eq
      have pos : (0 : Int) < M := by omega
      have one : (M : Int) * k < M * 1 := by omega
      have two : (M : Int) * (-1) < M * k := by omega
      have := (mul_lt_mul_iff_right₀ pos).mp two
      have := (mul_lt_mul_iff_right₀ pos).mp one
      omega
    subst this
    push_cast at eq
    omega

end BtcLean.Impl.ISA.Tape
