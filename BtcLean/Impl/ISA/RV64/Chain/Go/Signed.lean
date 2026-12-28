import BtcLean.Consensus.Header.MedianTimePast
import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # Signed integers

  btcd sorts block times as values of type int64. It keeps heights as values of type int32.

  Checked claims:
  * `median_sorted`: the middle element of the sorted times is the median of the
    consensus model.
  * `signed_height`: a small height survives a store and a load as a number of 32 bits.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Consensus
open BtcLean.Impl.ISA.Symbolic

/-- The `n` signed integers at `d`. -/
def signedWords (m : Memory) (d : Word) (n : Nat) : List Int :=
  (List.range n).map fun i => (readLE m (d + BitVec.ofNat 64 (8 * i)) 8).toInt

/-- Their number. -/
theorem signedWords_length (m : Memory) (d : Word) (n : Nat) : (signedWords m d n).length = n := by
  simp [signedWords]

/-- One more integer. -/
theorem signedWords_succ (m : Memory) (d : Word) (n : Nat) :
    signedWords m d (n + 1) =
      signedWords m d n ++ [(readLE m (d + BitVec.ofNat 64 (8 * n)) 8).toInt] := by
  simp [signedWords, List.range_succ]

/-- They depend on their bytes only. -/
theorem signedWords_same {m m' : Memory} {d : Word} {n : Nat} (small : 8 * n < 2 ^ 64)
    (same : Same (d, 8 * n) m m') : signedWords m' d n = signedWords m d n := by
  refine List.map_congr_left fun i mem => congrArg BitVec.toInt (read_agree fun x hit => ?_)
  have lt := List.mem_range.mp mem
  refine same x ?_
  have hit : (x - (d + BitVec.ofNat 64 (8 * i))).toNat < 8 := hit
  change (x - d).toNat < 8 * n
  bv_omega

/-- One of the integers. -/
theorem signedWords_get (m : Memory) (d : Word) {n i : Nat} (lt : i < n) :
    (signedWords m d n)[i]? = some (readLE m (d + BitVec.ofNat 64 (8 * i)) 8).toInt := by
  simp [signedWords, lt]

/-- The middle element of the sorted numbers is their median. -/
theorem median_sorted {values : List Nat} {sorted : List Int} (some : values ≠ [])
    (perm : sorted.Perm (values.map Int.ofNat)) (order : sorted.Pairwise (· ≤ ·)) :
    sorted[values.length / 2]? = Option.some (median values : Int) := by
  have other : ((values.insertionSort (· ≤ ·)).map Int.ofNat).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr ((List.pairwise_insertionSort (· ≤ ·) values).imp Int.ofNat_le.mpr)
  have eq : sorted = (values.insertionSort (· ≤ ·)).map Int.ofNat :=
    (perm.trans ((List.perm_insertionSort (· ≤ ·) values).map _).symm).eq_of_pairwise
      (fun _ _ _ _ => le_antisymm) order other
  have lt : values.length / 2 < (values.insertionSort (· ≤ ·)).length := by
    rw [List.length_insertionSort]
    have := List.length_pos_iff.mpr some
    omega
  rw [eq, List.getElem?_map, median, List.getElem?_eq_getElem lt]
  rfl

/-- A height that the program has stored and loaded as a number of 32 bits. -/
theorem signed_height (low : height < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 height)) =
      BitVec.ofNat 64 height := by
  have : BitVec.ofNat 64 height < 2147483648#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  bv_decide

end BtcLean.Impl.ISA.RV64.Go
