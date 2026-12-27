import BtcLean.Impl.ISA.Symbolic.Limbs

/-!
  # Small numbers and copied numbers in Core on x86-64

  Core counts bytes and bits in registers of 32 bits, and the compiler moves a
  256-bit number in words of 64 bits.

  Checked claims:
  * Four equal words give equal numbers.
  * The shift amounts that `SetCompact` and `GetCompact` compute from the number
    of bytes are the ones of the rule.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {m heap : Memory} {a b : Word} {k n : Nat}

/-- Four equal words give equal numbers. -/
theorem number_copied (one : readLE heap b 8 = readLE m a 8)
    (two : readLE heap (b + 8#64) 8 = readLE m (a + 8#64) 8)
    (three : readLE heap (b + 16#64) 8 = readLE m (a + 16#64) 8)
    (four : readLE heap (b + 24#64) 8 = readLE m (a + 24#64) 8) :
    number heap b 32 = number m a 32 := by
  rw [number_quads, number_quads, one, two, three, four]

/-- A right shift of a small number in 32 bits. -/
theorem shift_small32 (small : n < 2 ^ 32) (k : Nat) :
    BitVec.ofNat 32 n >>> k = BitVec.ofNat 32 (n / 2 ^ k) := by
  have le : n / 2 ^ k ≤ n := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small32 small,
    toNat_small32 (by omega)]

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

end BtcLean.Impl.ISA.X86.Chain
