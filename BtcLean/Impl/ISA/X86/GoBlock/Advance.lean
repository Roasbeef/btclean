import BtcLean.Impl.ISA.RV64.WideCounts

/-!
  # The pointer step of a Go slice expression on x86-64

  Go computes `p = p[64:]` without a branch. It adds 64 to the pointer only if
  capacity is left, so that the pointer never leaves its object.

  Checked claims:
  * The masked step is 64 if capacity is left.
  * A 32-bit sum of a new and an old word is the low half of its register.
-/

namespace BtcLean.Impl.ISA.X86.GoBlock

/-- The step of the pointer if `a` bytes of capacity are left. -/
theorem step_left {a : Nat} (some : 0 < a) (small : a < 2 ^ 63) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((-BitVec.ofNat 64 a).sshiftRight 63) &&& 64#32) =
      64#64 := by
  have mask := RV64.Wide.count_mask (a := 0) (b := a) (by decide) small
  rw [ite_eq_left some, show BitVec.ofNat 64 0 - BitVec.ofNat 64 a = -BitVec.ofNat 64 a from
    BitVec.zero_sub _] at mask
  rw [mask]
  decide

/-- The register with the sum of a new and an old word. -/
theorem sum_low {a b c : BitVec 32} (old : b = c) :
    BitVec.truncate 32 (BitVec.setWidth 64 (a + b)) = c + a := by
  rw [old, BitVec.add_comm]
  exact BitVec.setWidth_setWidth_of_le _ (by decide)

end BtcLean.Impl.ISA.X86.GoBlock
