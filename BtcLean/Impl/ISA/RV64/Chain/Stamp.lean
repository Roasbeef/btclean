import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.TimeArray

/-!
  # The block times that Core collects for the median

  `CBlockIndex::GetMedianTimePast` fills an array of eleven places from the
  end. The proofs for both processors use these facts.

  Checked claims:
  * `slots_stamp`: the collected times are those of the last eleven headers.
  * `eighth`: the number of times is the size of the array divided by eight.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (medianTimeSpan)
open BtcLean.Impl.ISA.Symbolic

variable {es : Branch}

/-- The time that the function stores at the index `j`. The tip is the last. -/
def stamp (es : Branch) (j : Nat) : Nat :=
  ((es.headers[10 - j]?).map fun x => x.time.toNat).getD 0

/-- The number of times as a shift of the size. -/
theorem eighth {n : Nat} (small : n < 2 ^ 32) :
    (BitVec.ofNat 64 (8 * n)).sshiftRight 3 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_small (by omega), toInt_small (by omega),
    Int.shiftRight_eq_div_pow]
  omega

/-- The collected times are those of the last eleven headers. -/
theorem slots_stamp (lo : Nat) (all : lo = 11 - min 11 es.length) :
    (slots (stamp es) lo 11).Perm
      ((es.headers.take medianTimeSpan).map fun x => x.time.toNat) := by
  have wide : es.headers.length = es.length := List.length_map _
  have size : (es.headers.take 11).length = 11 - lo := by
    rw [List.length_take, wide]
    omega
  have same : slots (stamp es) lo 11 =
      ((es.headers.take 11).map fun x => x.time.toNat).reverse := by
    refine List.ext_getElem ?_ fun i one two => ?_
    · rw [slots, List.length_map, List.length_range', List.length_reverse, List.length_map, size]
    · rw [slots, List.length_map, List.length_range'] at one
      have lt : 10 - (lo + i) < es.headers.length := by
        rw [wide]
        clear size
        omega
      simp only [slots, List.getElem_map, List.getElem_range', List.getElem_reverse, stamp,
        Nat.one_mul, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some,
        List.length_map, size, List.getElem_take]
      congr 3
      exact getElem_congr_idx (by omega)
  rw [same]
  exact List.reverse_perm _

end BtcLean.Impl.ISA.RV64.Chain
