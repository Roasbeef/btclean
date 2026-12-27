import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # How Go cuts a slice

  Go adds an offset to the pointer of a slice only if the new slice has a capacity. The
  compiler computes a mask from the sign of a difference.

  Checked claims:
  * `ones_negative`: the mask of a negative number has all bits.
  * `cut_offset`, `cut_after`: the offset is kept if there is room behind it.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.ISA.Symbolic

variable {a b j : Nat} {x : BitVec 64}

/-- The mask of a negative number has all bits. -/
theorem ones_negative (pos : 0 < j) (small : j < 2 ^ 63) :
    BitVec.sshiftRight (0#64 - BitVec.ofNat 64 j) 63 = BitVec.allOnes 64 := by
  have neg : (0#64 - BitVec.ofNat 64 j).msb = true := by
    rw [BitVec.msb_eq_decide, decide_eq_true_iff, BitVec.toNat_sub, toNat_small (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, neg, BitVec.getLsbD_allOnes, decide_eq_true hi,
    decide_eq_false (Nat.not_le.mpr hi)]
  simp only [Bool.not_false, Bool.true_and]
  split
  · rename_i lt
    obtain rfl : i = 0 := by omega
    rwa [BitVec.msb_eq_getLsbD_last] at neg
  · rfl

/-- The offset `a` of a slice with the capacity `b`. -/
theorem cut_offset (lt : a < b) (small : b < 2 ^ 63) :
    BitVec.ofNat 64 a &&& BitVec.sshiftRight (BitVec.ofNat 64 a - BitVec.ofNat 64 b) 63 =
      BitVec.ofNat 64 a := by
  have eq : BitVec.ofNat 64 a - BitVec.ofNat 64 b = 0#64 - BitVec.ofNat 64 (b - a) := by
    rw [← gap_ge (Nat.le_of_lt lt)]
    bv_omega
  rw [eq, ones_negative (by omega) (by omega), BitVec.and_allOnes]

/-- The offset `x` if `j` bytes of the capacity are left. -/
theorem cut_after (pos : 0 < j) (small : j < 2 ^ 63) :
    x &&& BitVec.sshiftRight (0#64 - BitVec.ofNat 64 j) 63 = x := by
  rw [ones_negative pos small, BitVec.and_allOnes]

end BtcLean.Impl.ISA.RV64.Go
