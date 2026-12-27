import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
# Words for the sizes of scripts on x86-64

The size field of a script counts 29 more than the contents if the contents lie
in a block. The code subtracts in 32 bits and extends the difference.

Checked claims:

* `block_size`: the code gets the size of contents in a block.
* `same_word`: a 32-bit comparison of small numbers.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.Symbolic

/-- The size of contents in a block. -/
theorem block_size {n : Nat} (small : n < 2 ^ 31) :
    ((BitVec.ofNat 64 (n + 29)).setWidth 32 - 29#32).signExtend 64 = BitVec.ofNat 64 n := by
  rw [narrow_ofNat, BitVec.ofNat_add, BitVec.add_sub_cancel]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), toInt_small32 small, toInt_small (by omega)]

/-- A test of a small number. -/
theorem same_word {n k : Nat} (one : n < 2 ^ 32) (two : k < 2 ^ 32) :
    BitVec.ofNat 32 n = BitVec.ofNat 32 k ↔ n = k := by
  rw [← BitVec.toNat_inj, toNat_small32 one, toNat_small32 two]

end BtcLean.Impl.ISA.X86.Chain
