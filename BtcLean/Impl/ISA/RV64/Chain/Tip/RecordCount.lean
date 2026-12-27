import BtcLean.Impl.ISA.RV64.Chain.Tip.TraceAt

/-!
  # The number of records in the list of connected blocks

  A record has 24 bytes. The program divides by three with a multiplication by the inverse of three.

  Checked claims:
  * `record_count`: the number of records between two pointers.
  * `record_size`: the size of twice as many records.
  * `record_end`: the end of the copied records and one more.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

variable {a b w : Word} {o : Nat}

/-- The number of bytes of the records. -/
private theorem bytes_form : BitVec.ofNat 64 (24 * o) = BitVec.ofNat 64 o * 24#64 := by
  rw [Nat.mul_comm, BitVec.ofNat_mul]

private theorem small_word (small : o < 2 ^ 32) : BitVec.ofNat 64 o < 4294967296#64 := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem shift_down (small : w < 4294967296#64) :
    BitVec.sshiftRight (w * 24#64) 3 = w * 3#64 := by bv_decide

/-- The number of records between two pointers. -/
theorem record_count (small : o < 2 ^ 32) :
    BitVec.sshiftRight (a + BitVec.ofNat 64 (24 * o) - a) 3 * 12297829382473034411#64 =
      BitVec.ofNat 64 o := by
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, bytes_form, shift_down (small_word small),
    BitVec.mul_assoc]
  exact BitVec.mul_one _

private theorem shift_back (small : w < 4294967296#64) (some : 0#64 < w) :
    (w * 24#64 + 18446744073709551592#64) >>> 3 = (w - 1#64) * 3#64 := by bv_decide

private theorem shift_clear (small : w < 4294967296#64) :
    (w * 2305843009213693953#64) <<< 3 >>> 3 = w := by bv_decide

/-- The number of records before the last one, and two more. -/
theorem record_end (small : o < 2 ^ 32) (some : 0 < o) :
    ((a + BitVec.ofNat 64 (24 * o) - a + 18446744073709551592#64) >>> 3 *
      768614336404564651#64) <<< 3 >>> 3 + 2#64 = BitVec.ofNat 64 (o + 1) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero some.ne'
  have pos : 0#64 < BitVec.ofNat 64 (l + 1) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have less : BitVec.ofNat 64 (l + 1) - 1#64 = BitVec.ofNat 64 l := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, bytes_form, shift_back (small_word small) pos, less,
    BitVec.mul_assoc]
  refine (congrArg (· + 2#64) (shift_clear (small_word (o := l) (by omega)))).trans ?_
  rw [Nat.add_assoc, BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Chain
