import BtcLean.Impl.ISA.Core.CacheTableFields

/-!
  # Indices of the entries in Core's signature cache

  The compiled code keeps the index of an entry in a 32-bit integer. It shifts
  this integer to find the entry, its mark and the word with its age.

  Checked claims:
  * For fewer than 2^31 entries the shifts give the addresses of the model.
-/

namespace BtcLean.Impl.ISA.Core.CacheIndex

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {v : Word} {i : Nat}

/-- An index as a number. -/
theorem value (small : i < 2 ^ 31) : (word i).toNat = i := by
  rw [word, BitVec.toNat_ofNat]; omega

/-- It is below the sign bit. -/
theorem below (small : i < 2 ^ 31) : word i < 0x80000000#64 := by
  change (word i).toNat < _
  rw [value small]
  exact small

/-- An index as the code computes it from a 32-bit load. -/
theorem index (small : v.toNat < 2 ^ 31) : (v.truncate 32).signExtend 64 = v := by
  have : v < 0x80000000#64 := small
  bv_decide

/-- The same for a load that clears the upper half. -/
theorem unsigned (small : v.toNat < 2 ^ 31) : (v.truncate 32).zeroExtend 64 = v := by
  have : v < 0x80000000#64 := small
  bv_decide

/-- An index is not changed by the upper half of a register. -/
theorem flat (small : i < 2 ^ 31) : ((word i).truncate 32).zeroExtend 64 = word i :=
  unsigned (by rw [value small]; exact small)

/-- An index is zero only if the number is. -/
theorem positive (small : i < 2 ^ 31) (pos : 0 < i) : word i ≠ 0#64 := fun eq => by
  have := value small
  rw [eq] at this
  exact absurd (show 0 = i from this) (by omega)

/-- The next index. -/
theorem next (small : i + 1 < 2 ^ 31) :
    ((word i + 1).truncate 32).signExtend 64 = word (i + 1) := by
  have step : word i + 1 = word (i + 1) := by
    rw [word, word, BitVec.ofNat_add]; rfl
  rw [step]
  exact index (by rw [value small]; exact small)

/-- The offset of an entry as the code computes it from its index. -/
theorem slot (small : v.toNat < 2 ^ 31) : (v <<< 32) >>> 27 = word (32 * v.toNat) := by
  have short : v < 0x80000000#64 := small
  have shape : (v <<< 32) >>> 27 = 32#64 * v := by bv_decide
  rw [shape]
  apply BitVec.eq_of_toNat_eq
  rw [word, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rfl

/-- An index as the code computes it with two shifts. -/
theorem wide (small : v.toNat < 2 ^ 31) : (v <<< 32) >>> 32 = v := by
  have : v < 0x80000000#64 := small
  bv_decide

/-- The offset of an entry from such an index. -/
theorem times (small : v.toNat < 2 ^ 31) : v <<< 5 = word (32 * v.toNat) := by
  rw [← slot small]
  have : v < 0x80000000#64 := small
  bv_decide

/-- The offset of the mark of an entry. -/
theorem mark (small : i < 2 ^ 31) :
    (((word i).truncate 32) >>> 3).signExtend 64 = word (i / 8) := by
  have short := below small
  have shape : (((word i).truncate 32) >>> 3).signExtend 64 = word i >>> 3 := by bv_decide
  rw [shape]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, value small, Nat.shiftRight_eq_div_pow, word, BitVec.toNat_ofNat]
  omega

/-- The same offset from a value without an extension. -/
theorem byte (v : Word) : v >>> 3 = word (v.toNat / 8) := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, word, BitVec.toNat_ofNat]
  omega

/-- The offset of the word with the age of an entry. -/
theorem epoch (small : i < 2 ^ 31) :
    (((word i).truncate 32) >>> 6).signExtend 64 <<< 3 = word (8 * (i / 64)) := by
  have short := below small
  have shape : (((word i).truncate 32) >>> 6).signExtend 64 <<< 3 = (word i >>> 6) <<< 3 := by
    bv_decide
  rw [shape]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, value small, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, word, BitVec.toNat_ofNat]
  omega

/-- The same offset with an arithmetic shift. -/
theorem signed (small : i < 2 ^ 31) : (word i).sshiftRight 6 <<< 3 = word (8 * (i / 64)) := by
  rw [← epoch small]
  have short := below small
  bv_decide

/-- The same offset with a mask. -/
theorem masked (small : i < 2 ^ 31) :
    ((word i >>> 3 &&& 536870904#64).truncate 32).zeroExtend 64 = word (8 * (i / 64)) := by
  rw [← epoch small]
  have short := below small
  bv_decide

end BtcLean.Impl.ISA.Core.CacheIndex
