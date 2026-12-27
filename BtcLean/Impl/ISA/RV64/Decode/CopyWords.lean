import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.RV64.Decode.Chunk
import Std.Tactic.BVDecide

/-!
  # The addresses in btcd's copy loops

  Go does not compute an address behind the end of an array. An empty part of an array has
  the address of the array.

  Checked claims:

  * `mask_offset`: the address of the free part of the array.
  * `mask_length`: the address of the copied part of the array.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)

variable {a b : Nat}

private theorem mask_words (x y : Word) (le : x ≤ y) (small : y < 9223372036854775808#64) :
    x &&& (x - y).sshiftRight 63 = if x = y then 0#64 else x := by
  bv_decide

private theorem mask_zero (x y : Word) (small : y < 9223372036854775808#64) :
    x &&& (0#64 - y).sshiftRight 63 = if y = 0#64 then 0#64 else x := by
  bv_decide

private theorem word_eq (one : a < 2 ^ 63) (two : b < 2 ^ 63) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The difference of two small numbers. -/
theorem word_sub (le : b ≤ a) (small : a < 2 ^ 63) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The offset `b` in an array of `a` bytes. -/
theorem mask_offset (le : b ≤ a) (small : a < 2 ^ 63) :
    BitVec.ofNat 64 b &&& (BitVec.ofNat 64 b - BitVec.ofNat 64 a).sshiftRight 63 =
      if b = a then 0#64 else BitVec.ofNat 64 b := by
  rw [mask_words]
  · simp only [word_eq (show b < 2 ^ 63 by omega) small]
  · simp only [BitVec.le_def, BitVec.toNat_ofNat]
    omega
  · simp only [BitVec.lt_def, BitVec.toNat_ofNat]
    omega

/-- The offset `b` of `a` bytes. -/
theorem mask_length (small : a < 2 ^ 63) :
    BitVec.ofNat 64 b &&& (0#64 - BitVec.ofNat 64 a).sshiftRight 63 =
      if a = 0 then 0#64 else BitVec.ofNat 64 b := by
  rw [mask_zero]
  · simp only [word_eq small (show 0 < 2 ^ 63 by decide)]
  · simp only [BitVec.lt_def, BitVec.toNat_ofNat]
    omega

end BtcLean.Impl.ISA.RV64.Decode
