import BtcLean.Impl.ISA.StackBlock

/-!
  # The length of a caller range

  A caller range overlaps no byte of the stack block. Both lie in the same
  address space, so the block bounds the length of the range.

  Checked claims:
  * The two sizes add up to at most the size of the address space.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word)

variable {z : Word × Nat} {sp a : Word} {n : Nat}

/-- A range outside a block fits in the rest of the address space. -/
theorem StackBlock.Away.length_le (h : StackBlock.Away z sp a n) (some : 0 < z.2)
    (small : z.2 ≤ 2 ^ 64) : n + z.2 ≤ 2 ^ 64 := by
  by_contra long
  have bound := (a - (sp + z.1)).isLt
  have first := h 0 (by omega)
  rw [BitVec.add_zero] at first
  have last := h (2 ^ 64 - (a - (sp + z.1)).toNat) (by omega)
  have zero : a + BitVec.ofNat 64 (2 ^ 64 - (a - (sp + z.1)).toNat) - (sp + z.1) = 0 := by
    have swap : a + BitVec.ofNat 64 (2 ^ 64 - (a - (sp + z.1)).toNat) - (sp + z.1) =
        a - (sp + z.1) + BitVec.ofNat 64 (2 ^ 64 - (a - (sp + z.1)).toNat) := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
        BitVec.add_comm (BitVec.ofNat 64 _)]
    rw [swap]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  rw [zero] at last
  exact absurd last (Nat.not_le.mpr some)

end BtcLean.Impl.ISA
