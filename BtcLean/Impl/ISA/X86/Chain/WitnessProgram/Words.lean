import BtcLean.Impl.ISA.X86.Chain.SizeWords

/-!
# Words in Core's witness program test on x86-64

The code looks at the first two bytes of the script. It tests the first one with
a difference of 8 bits.

Checked claims:

* `byte_word`, `byteWord_zero`: a byte in a register and its test for zero.
* `byte_distance`, `byte_number`: the test for `OP_1` to `OP_16` and the version
  of such an opcode.
* `block_range`, `block_count`: the size field for contents in a block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.Symbolic

/-- A byte in a register. -/
theorem byte_word {n : Nat} (byte : n < 256) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The test of a byte for zero. -/
theorem byteWord_zero {n : Nat} (byte : n < 256) :
    BitVec.setWidth 8 (BitVec.ofNat 64 n) = 0#8 ↔ n = 0 := by
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The distance of a byte from the opcode of the number 1. -/
theorem byte_distance {n : Nat} (byte : n < 256) :
    15 < (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 n + 18446744073709551535#64)))).toNat ↔ ¬(0x51 ≤ n ∧ n ≤ 0x60) := by
  revert n
  decide +kernel

/-- The number that an opcode pushes. -/
theorem byte_number {n : Nat} (low : 0x51 ≤ n) (high : n ≤ 0x60) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n) - 80#32) =
      BitVec.ofNat 64 (n - 0x50) := by
  have := (by decide +kernel : ∀ n ≤ 0x60, 0x51 ≤ n → BitVec.setWidth 64 (BitVec.setWidth 32
    (BitVec.ofNat 64 n) - 80#32) = BitVec.ofNat 64 (n - 0x50))
  exact this n high low

/-- The test of the size field for contents in a block. -/
theorem block_range {n : Nat} (small : n < 2 ^ 30) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (n + 29)) +
      18446744073709551583#64)).toNat ≤ 38 ↔ 4 ≤ n ∧ n ≤ 42 := by
  by_cases four : 4 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le four
    rw [wide_small (by omega), show BitVec.ofNat 64 (4 + k + 29) + 18446744073709551583#64 =
      BitVec.ofNat 64 k by
        rw [show 4 + k + 29 = k + 33 by omega, BitVec.ofNat_add, BitVec.add_assoc]
        exact BitVec.add_zero _, narrow_ofNat, toNat_small32 (by omega)]
    omega
  · have few : n < 4 := by omega
    have := (by decide +kernel : ∀ n < 4, ¬(BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.ofNat 32 (n + 29)) + 18446744073709551583#64)).toNat ≤ 38) n few
    exact iff_of_false this fun h => four h.1

/-- The size of contents in a block, without a sign. -/
theorem block_count {n : Nat} (small : n < 2 ^ 30) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (n + 29) - 29#32) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.Chain
