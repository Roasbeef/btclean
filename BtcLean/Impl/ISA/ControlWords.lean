import BtcLean.Impl.ISA.TaprootPath

/-!
  # Word arithmetic of the control block parser

  The compiled parser of a control block checks its length with signed
  comparisons and a mask, and it computes the capacity of the path without a
  branch. The facts hold for every architecture.

  Checked claims:
  * The compiled length test finds the remainder of a division by 32.
  * The mask is 33 unless the capacity ends at the path.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {cap : Word} {n : Nat}

/-- A small number stays the same as a signed number. -/
theorem small_int (small : n < 2 ^ 63) : (word n).toInt = n := by
  have num : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), num]

/-- The length after the first 33 bytes. -/
theorem rest_word (low : 33 ≤ n) : (word n : Word) + -33 = word (n - 33) := by
  have split : (word n : Word) = word (n - 33) + 33 := by
    conv_lhs => rw [show n = n - 33 + 33 by omega]
    exact BitVec.ofNat_add _ _
  rw [split, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- The low five bits are the remainder. -/
theorem rest_low (n : Nat) : (word n &&& 31 : Word) = word (n % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (31 : Word).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [word, BitVec.toNat_ofNat]
  omega

/-- The compiled test for a rest of the capacity. -/
theorem rest_mask (large : 33 ≤ cap.toNat) (small : cap.toNat < 2 ^ 63) :
    BitVec.sshiftRight (0 - (cap + -33)) 63 &&& 33 = if cap = 33 then 0 else 33 := by
  have low : 33#64 ≤ cap := large
  have high : cap < 0x8000000000000000#64 := small
  split <;> bv_decide

end BtcLean.Impl.ISA.Taproot
