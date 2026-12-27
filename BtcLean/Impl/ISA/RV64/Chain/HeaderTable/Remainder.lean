import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.TimeArray

/-!
  # Words for the buckets of the header table

  Checked claims:
  * `bucket_word`: the remainder that the code computes selects the bucket.
  * `shown_word`: a word of an array of words can be read.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {n i : Nat} {k : Hash256} {a : Word}

/-- The parts of a word table at an index. -/
theorem shown_word {read : Word → Prop} (own : Shown read 8 (a, 8 * n))
    (lt : i < n) :
    Shown read 8 (a + BitVec.ofNat 64 (8 * i), 8) := by
  refine ⟨?_, own.read.field (8 * i) 8 (by omega)⟩
  have := own.aligned
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
  omega

/-- The remainder that selects the bucket. -/
theorem bucket_word (some : 0 < n) (few : n ≤ 2 ^ 23) :
    remainder false (hashCode k) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (bucketOf n k) := by
  have lt : bucketOf n k < n := Nat.mod_lt _ some
  have nonzero : ¬BitVec.ofNat 64 n = 0 := fun zero =>
    absurd (ofNat_zero (by omega) zero) (by omega)
  rw [remainder, ite_eq_right nonzero, ite_eq_right Bool.false_ne_true]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.umod_eq, BitVec.toNat_umod, toNat_small (by omega), toNat_small (by omega), bucketOf]

end BtcLean.Impl.ISA.RV64.Chain
