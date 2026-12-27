import BtcLean.Impl.ISA.X86.Chain.Go.Compare

/-!
  # Tests of the last output index on x86-64

  A null outpoint has the largest index. The program compares four bytes with it.

  Checked claims:
  * `last_index`: the comparison of four bytes is a comparison of numbers.
-/

namespace BtcLean.Impl.ISA.X86.Go

/-- A comparison of an output index with the largest one. -/
theorem last_index (v : UInt32) : BitVec.setWidth 32 (BitVec.ofNat 64 v.toNat) = 4294967295#32 ↔
    BitVec.ofNat 64 v.toNat = 4294967295#64 := by
  have lt := v.toNat_lt
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.Go
