import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.Initial

/-!
  # Counting the records of a Core transaction vector

  Both compilers divide the byte distance between the two vector
  pointers by the record size. They shift by three and multiply by an
  inverse modulo 2^64. Each stride is an odd number of eight-byte words.

  Checked claims:
  * The input expression yields the exact number of 104-byte records.
  * The output expression yields the exact number of 40-byte records.
-/

namespace BtcLean.Impl.ISA.Core.VectorCount

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {a b : Word} {n : Nat}

private theorem count {inv : Word} {width : Nat}
    (gap : b.toNat = a.toNat + 8 * (n * width)) (small : 8 * (n * width) < 2 ^ 63)
    (inverse : BitVec.ofNat 64 width * inv = 1#64) :
    (b - a).sshiftRight 3 * inv = word n := by
  have dist : (b - a).toNat = 8 * (n * width) := by
    rw [BitVec.toNat_sub]
    omega
  have clear : (b - a).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, dist]
    omega
  have shifted : (b - a).sshiftRight 3 = BitVec.ofNat 64 (n * width) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sshiftRight_of_msb_false clear, dist, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [shifted, BitVec.ofNat_mul, BitVec.mul_assoc, inverse, BitVec.mul_one]

/-- The exact input byte distance yields the input count. -/
theorem inputs (gap : b.toNat = a.toNat + 104 * n) (small : n ≤ 2 ^ 15) :
    (b - a).sshiftRight 3 * 5675921253449092805 = word n :=
  count (width := 13) (by omega) (by omega) (by decide)

/-- The exact output byte distance yields the output count. -/
theorem outputs (gap : b.toNat = a.toNat + 40 * n) (small : n ≤ 2 ^ 17) :
    (b - a).sshiftRight 3 * 14757395258967641293 = word n :=
  count (width := 5) (by omega) (by omega) (by decide)

end BtcLean.Impl.ISA.Core.VectorCount
