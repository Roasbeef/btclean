import BtcLean.Impl.ISA.RV64.Chain.HashWords
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Remainder

/-!
  # Comparing block hashes in the registers of x86-64

  The compiler inlines the comparison of two hashes as two tests. Each of them
  combines the differences of two double words with a bitwise or. The
  processor computes the bucket of a hash code with an unsigned division.

  Checked claims:
  * `pair_same`: a test finds whether two pairs of words agree.
  * `hash_pairs`: a hash is equal to the one of a node if and only if both tests succeed.
  * `bucket_umod`: the remainder of the division is the number of the bucket.
  * `bucket_divides`: the division raises no exception.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic

variable {m heap : Memory} {a b : Word} {x y k : Hash256} {n : Nat}

/-- The bitwise or of two differences is zero if both pairs of words agree. -/
theorem pair_same (s t v w : Word) : (s ^^^ t) ||| (v ^^^ w) = 0#64 ↔ s = t ∧ v = w := by
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]

/-- A hash is equal to the one of the node at `b` if and only if both tests succeed. -/
theorem hash_pairs (one : Spells a x.bytes m) (two : Spells (b + 8#64) y.bytes heap) : x = y ↔
    (readLE m (a + 8#64) 8 = readLE heap (b + 16#64) 8 ∧
        readLE m a 8 = readLE heap (b + 8#64) 8) ∧
      readLE m (a + 24#64) 8 = readLE heap (b + 32#64) 8 ∧
      readLE m (a + 16#64) 8 = readLE heap (b + 24#64) 8 := by
  have words := hash_words one two
  simp only [BitVec.add_assoc, addLiterals] at words
  rw [words]
  tauto

/-- The number of buckets in a register is not zero. -/
theorem bucket_divides (some : 0 < n) (few : n ≤ 2 ^ 25) : ¬BitVec.ofNat 64 n = 0#64 :=
  fun zero => absurd (ofNat_zero (by omega) zero) (by omega)

/-- The remainder that selects the bucket. -/
theorem bucket_umod (some : 0 < n) (few : n ≤ 2 ^ 25) :
    hashCode k % BitVec.ofNat 64 n = BitVec.ofNat 64 (bucketOf n k) := by
  have lt : bucketOf n k < n := Nat.mod_lt _ some
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, toNat_small (by omega), toNat_small (by omega), bucketOf]

end BtcLean.Impl.ISA.X86.Chain
