import BtcLean.Impl.ISA.RV64.Chain.SetCompact
import BtcLean.Impl.ISA.Symbolic.Limbs

/-!
  # Small numbers in Core on x86-64

  Core counts bytes and bits in registers of 32 bits and tests a flag in a
  register of 8 bits.

  Checked claims:
  * The shift amounts that `SetCompact` and `GetCompact` compute from the number
    of bytes are the ones of the rule.
  * `sdiv_small`, `srem_small`: a signed division of small numbers gives the
    quotient and the remainder of the natural numbers.
  * `flag_test`: the test of a byte finds the flag.
  * `store_low`: a store of four bytes needs only the low half of a word.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.ISA.RV64.Chain (flag)
open BtcLean.Impl.ISA.Symbolic

variable {k n : Nat}

/-- The test of a flag in a register of 8 bits. -/
theorem flag_test {b : Bool} : (flag b).setWidth 8 = 0#8 ↔ b = false := by cases b <;> decide

/-- A right shift of a small number in 32 bits. -/
theorem shift_small32 (small : n < 2 ^ 32) (k : Nat) :
    BitVec.ofNat 32 n >>> k = BitVec.ofNat 32 (n / 2 ^ k) := by
  have le : n / 2 ^ k ≤ n := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small32 small,
    toNat_small32 (by omega)]

/-- A division by a small positive number has a result. -/
theorem division_some {b : Nat} (small : b < 2 ^ 63) (pos : 0 < b) :
    ¬BitVec.ofNat 64 b = 0#64 ∧ ¬BitVec.ofNat 64 b = 18446744073709551615#64 := by
  constructor <;> intro eq <;>
    exact absurd ((ofNat_same (by omega) (by decide)).mp eq) (by omega)

private theorem positive_small {a : Nat} (small : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt, toNat_small (by omega)]
  omega

/-- Signed division of small numbers. -/
theorem sdiv_small {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).sdiv (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  have le : a / b ≤ a := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.sdiv, positive_small ha, positive_small hb]
  change (BitVec.ofNat 64 a / BitVec.ofNat 64 b).toNat = _
  rw [BitVec.toNat_udiv, toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]

/-- The remainder of small numbers. -/
theorem srem_small {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).srem (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  have le : a % b ≤ a := Nat.mod_le _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.srem, positive_small ha, positive_small hb]
  change (BitVec.ofNat 64 a % BitVec.ofNat 64 b).toNat = _
  rw [BitVec.toNat_umod, toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]

/-- The height of the entry `b - 1` steps below the height `a`, in 32 bits. -/
theorem back_small {a b : Nat} (le : b ≤ a + 1) :
    (BitVec.ofNat 64 a).setWidth 32 - (BitVec.ofNat 64 b).setWidth 32 + 1#32 =
      BitVec.ofNat 32 (a + 1 - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [narrow_ofNat, narrow_ofNat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The bits of the bytes above the third. -/
theorem bits_above (low : 3 < k) (high : k < 256) :
    ((BitVec.ofNat 64 k <<< 3 + 18446744073709551592#64).setWidth 32).toNat = 8 * (k - 3) := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The bits that are missing up to the third byte. -/
theorem bits_below (low : k ≤ 3) :
    ((3#32 - BitVec.ofNat 32 k) <<< 3).toNat = 8 * (3 - k) := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- A store of four bytes writes the low half of a word. -/
theorem store_low (m : Memory) (a x : Word) :
    storeLE 4 m a ((x.setWidth 32).setWidth 64) = storeLE 4 m a x := by
  funext b
  simp only [storeLE]
  split_ifs with h
  · apply BitVec.eq_of_getLsbD_eq
    intro i lt
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    rw [decide_eq_true (by omega : 8 * (b - a).toNat + i < 32),
      decide_eq_true (by omega : 8 * (b - a).toNat + i < 64)]
    simp only [Bool.true_and]
  · rfl

end BtcLean.Impl.ISA.X86.Chain
