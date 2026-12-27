import BtcLean.Impl.Btcd.RiscV.Machine
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide

/-!
  # The arithmetic of an inlined copy on x86-64

  GCC replaces a short call of `memcpy` by loads and stores. A copy of at least
  8 bytes moves the first and the last word, then the words between them that
  are aligned at the destination. The size is a register of 32 or 64 bits.

  Checked claims:
  * The address of the last word, the next aligned address and the number of
    bytes that the loop moves have the expected values.
-/

namespace BtcLean.Impl.ISA.X86.InlineWords

open BtcLean.Impl.Btcd.RiscV (Word)

variable {x : BitVec 32}

/-- The address in the loop. -/
theorem counter (j d : Nat) (y : Word) (few : 8 * j < 2 ^ 32) :
    y + (BitVec.ofNat 64 d + (BitVec.ofNat 32 (8 * j)).setWidth 64) =
      y + BitVec.ofNat 64 (d + 8 * j) := by
  have : (BitVec.ofNat 32 (8 * j)).toNat = 8 * j := by rw [BitVec.toNat_ofNat]; omega
  bv_omega

/-- The address of the last word. -/
theorem behind (y : Word) {w : Nat} (big : w ≤ x.toNat) :
    y + (x.setWidth 64 + (0#64 - BitVec.ofNat 64 w)) = y + BitVec.ofNat 64 (x.toNat - w) := by
  have := x.isLt
  bv_omega

/-- The size of the aligned part. -/
theorem mask (y : BitVec 32) :
    y &&& 4294967288#32 = BitVec.ofNat 32 (8 * (y.toNat / 8)) := by
  have : y &&& 4294967288#32 = (y >>> 3) <<< 3 := by bv_decide
  rw [this]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- The aligned address in the first eight bytes behind the start. -/
theorem aligned (y : Word) : ∃ d, 1 ≤ d ∧ d ≤ 8 ∧
    y + 8#64 &&& 18446744073709551608#64 = y + BitVec.ofNat 64 d := by
  have low : 1#64 ≤ (y + 8#64 &&& 18446744073709551608#64) - y := by bv_decide
  have high : (y + 8#64 &&& 18446744073709551608#64) - y ≤ 8#64 := by bv_decide
  refine ⟨((y + 8#64 &&& 18446744073709551608#64) - y).toNat, low, high, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [BitVec.add_comm y (_ - y), BitVec.sub_add_cancel]

end BtcLean.Impl.ISA.X86.InlineWords
