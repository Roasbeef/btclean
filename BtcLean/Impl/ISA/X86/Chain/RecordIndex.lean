import Mathlib.Data.BitVec

/-!
# The index of a loop over the inputs on x86-64

Checked claims:

* `record_offset`: the code computes the offset of a record of 104 bytes with shifts.
* `next_index`: the step of an index in a register of 32 bits.
-/

namespace BtcLean.Impl.ISA.X86.Chain

variable {i : Nat}

/-- The offset of the record `i`. -/
theorem record_offset (i : Nat) : (BitVec.ofNat 64 i + (BitVec.ofNat 64 i +
    BitVec.ofNat 64 i <<< 1) <<< 2) <<< 3 = BitVec.ofNat 64 (104 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The step of an index of 32 bits. -/
theorem next_index (small : i + 1 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i + 1#64)) =
      BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.Chain
