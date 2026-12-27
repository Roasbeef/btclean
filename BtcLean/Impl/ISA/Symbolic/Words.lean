import BtcLean.Impl.ISA.RV64.WideMachine

/-!
  # Small integers in 64-bit registers

  Compiled code keeps a 32-bit integer in a register that repeats its sign.
  A proof about sizes, heights and offsets speaks of natural numbers. These
  rules move between the two views.

  Checked claims:
  * Narrowing undoes both extensions.
  * A small number has the same value as a signed and as an unsigned word.
  * Division of small numbers is division of natural numbers.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.ISA.RV64.Wide (quotient remainder)

/-- Narrowing undoes the extension by the sign. -/
theorem narrow_signed (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  ext i h
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [h, show i < 64 by omega]

/-- Narrowing undoes the extension by zeros. -/
theorem narrow_wide (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by simp

/-- Clearing the lowest bit of an even address changes nothing. -/
theorem even_target (x : BitVec 64) (even : x.toNat % 2 = 0) :
    x &&& 18446744073709551614#64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases i with _ | i
  · rw [Nat.testBit_zero, Nat.testBit_zero, even]
    rfl
  · by_cases lt : i + 1 < 64
    · have all : ∀ j < 63, (18446744073709551614#64).toNat.testBit (j + 1) = true := by decide
      rw [all i (by omega), Bool.and_true]
    · rw [Nat.testBit_lt_two_pow
        (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl

variable {a b : Nat}

/-- The value of a small number. -/
theorem toNat_small (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The value of a small number in 32 bits. -/
theorem toNat_small32 (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The signed value of a small number. -/
theorem toInt_small (h : a < 2 ^ 63) : (BitVec.ofNat 64 a).toInt = a := by
  rw [BitVec.toInt_eq_toNat_cond, toNat_small (by omega), ite_eq_left (by omega)]

/-- The signed value of a small number in 32 bits. -/
theorem toInt_small32 (h : a < 2 ^ 31) : (BitVec.ofNat 32 a).toInt = a := by
  rw [BitVec.toInt_eq_toNat_cond, toNat_small32 (by omega), ite_eq_left (by omega)]

/-- Narrowing a number. -/
theorem narrow_ofNat (a : Nat) : (BitVec.ofNat 64 a).setWidth 32 = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Extending a small number by its sign. -/
theorem signed_small (h : a < 2 ^ 31) :
    (BitVec.ofNat 32 a).signExtend 64 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), toInt_small32 h, toInt_small (by omega)]

/-- Extending a small number by zeros. -/
theorem wide_small (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).setWidth 64 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_small32 h, BitVec.toNat_ofNat]

/-- Signed division of small numbers. -/
theorem quotient_small (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (pos : 0 < b) :
    quotient true (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = BitVec.ofNat 32 (a / b) := by
  have nonzero : BitVec.ofNat 32 b ≠ 0 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [toNat_small32 (by omega)] at this
    exact absurd this (by simp; omega)
  have small : a / b < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self a b) (by omega)
  rw [quotient, ite_eq_right nonzero, ite_eq_left rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv_of_ne_or_ne, toInt_small32 ha, toInt_small32 hb,
    toInt_small32 (lt_of_le_of_lt (Nat.div_le_self a b) ha)]
  · rfl
  · right
    intro eq
    have := congrArg BitVec.toInt eq
    rw [toInt_small32 hb] at this
    revert this
    simp

/-- The remainder of small numbers. -/
theorem remainder_small (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    remainder true (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = BitVec.ofNat 32 (a % b) := by
  rcases Nat.eq_zero_or_pos b with rfl | pos
  · rw [Nat.mod_zero]
    rfl
  have nonzero : BitVec.ofNat 32 b ≠ 0 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [toNat_small32 (by omega)] at this
    exact absurd this (by simp; omega)
  rw [remainder, ite_eq_right nonzero, ite_eq_left rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, toInt_small32 ha, toInt_small32 hb,
    toInt_small32 (lt_of_le_of_lt (Nat.mod_le a b) ha)]
  rfl

end BtcLean.Impl.ISA.Symbolic
