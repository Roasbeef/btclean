import BtcLean.Block.BlockHeader
import Mathlib.Data.List.Sort
/-!
  # Median time past

  Bitcoin Core v28.0 computes the median time past of a block index entry in
  `CBlockIndex::GetMedianTimePast` (`src/chain.h:276-290`): it collects the
  timestamps of the entry and of up to `nMedianTimeSpan - 1 = 10` of its
  ancestors, sorts them, and returns the element at index `n / 2`, where `n`
  is the number of timestamps collected. A chain shorter than eleven blocks
  gives fewer than eleven timestamps, and the same index rule applies, so for
  an even count the upper of the two middle elements is returned.

  `medianTimePast previous` takes the headers tip-first: the head is the entry
  Core calls the method on (for a header being validated, its parent
  `pindexPrev`), and the rest are that entry's ancestors, newest first.
  Core's array is ordered oldest first, but the array is sorted before it is
  read, so the order of the input does not change the result. Timestamps are
  the unsigned 32-bit `nTime` field read as a natural number, which is what
  Core's cast to `int64_t` gives.

  Core never calls the method without a block index entry, so it never
  computes the median of no timestamps. Here `median []` is `0`; the rules
  that use `medianTimePast` document what that choice means for them.

  Checked claims:

  * `le_median_iff`: a value is at most the median of a nonempty list exactly
    when at most `length / 2` of the list's elements are smaller than it.
  * `median_mem`: the median of a nonempty list is one of its elements.
  * `medianTimePast_take`: the median time past depends only on the first
    eleven headers of the list, the entry itself and its ten nearest
    ancestors.
  * `medianTimePast_mem`: for a nonempty list, the median time past is the
    timestamp of one of those eleven headers.
  * `medianTimePast_le_cons`: putting on top of the list a header whose time
    is greater than the list's median time past gives a list whose median
    time past is at least as large. `Timestamp.lean` applies this to every
    chain that satisfies Core's `time-too-old` rule.
-/

namespace BtcLean.Consensus

/-- The number of most recent block timestamps the median time past is taken
over: Core's `CBlockIndex::nMedianTimeSpan` (`src/chain.h:276`). -/
def medianTimeSpan : Nat := 11

/-- The element at index `length / 2` of the list sorted in non-decreasing
order, or `0` for the empty list: the selection `GetMedianTimePast` makes
after `std::sort` (`src/chain.h:288-289`). -/
def median (values : List Nat) : Nat :=
  (values.insertionSort (· ≤ ·))[values.length / 2]?.getD 0

/-- The median time past of the tip of a tip-first header list: the median of
the timestamps of its first `medianTimeSpan` headers
(`CBlockIndex::GetMedianTimePast`, `src/chain.h:278-290`). -/
def medianTimePast (previous : List BlockHeader) : Nat :=
  median ((previous.take medianTimeSpan).map fun header => header.time.toNat)

/-! ## The rank of an element of a sorted list -/

/-- In a list sorted in non-decreasing order, a value is at most the element
at index `index` exactly when at most `index` elements of the list are
smaller than the value. -/
theorem le_getElem_iff_countP_lt_le {sorted : List Nat}
    (hsorted : sorted.Pairwise (· ≤ ·)) {index : Nat} (hindex : index < sorted.length)
    (value : Nat) :
    value ≤ sorted[index] ↔ sorted.countP (fun x => decide (x < value)) ≤ index := by
  induction sorted generalizing index with
  | nil => simp at hindex
  | cons head tail ih =>
    rw [List.pairwise_cons] at hsorted
    have none_below (hle : value ≤ head) :
        tail.countP (fun x => decide (x < value)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      have := hsorted.1 x hx
      simp only [decide_eq_true_eq, not_lt]
      omega
    cases index with
    | zero =>
      simp only [List.getElem_cons_zero, List.countP_cons, decide_eq_true_eq,
        Nat.le_zero, Nat.add_eq_zero_iff]
      constructor
      · intro hle
        exact ⟨none_below hle, by simp; omega⟩
      · rintro ⟨-, hhead⟩
        by_contra hlt
        simp at hhead
        omega
    | succ index =>
      simp only [List.getElem_cons_succ, List.countP_cons, decide_eq_true_eq]
      have hindex' : index < tail.length := by simp at hindex; omega
      rw [ih hsorted.2 hindex']
      by_cases hlt : head < value
      · simp [hlt]
      · have hle : value ≤ head := by omega
        have := hsorted.1 _ (List.getElem_mem hindex')
        simp only [hlt, ↓reduceIte, Nat.add_zero, none_below hle]
        omega

/-- A value is at most the median of a nonempty list exactly when at most
`length / 2` of the list's elements are smaller than it. -/
theorem le_median_iff {values : List Nat} (hne : values ≠ []) (value : Nat) :
    value ≤ median values ↔
      values.countP (fun x => decide (x < value)) ≤ values.length / 2 := by
  have hperm := List.perm_insertionSort (· ≤ ·) values
  have hlen : values.length / 2 < (values.insertionSort (· ≤ ·)).length := by
    rw [hperm.length_eq]
    have : 0 < values.length := List.length_pos_iff.mpr hne
    omega
  have hsorted := List.pairwise_insertionSort (· ≤ ·) values
  rw [median, List.getElem?_eq_getElem hlen, Option.getD_some,
    le_getElem_iff_countP_lt_le hsorted hlen, hperm.countP_eq]

/-- The median of a nonempty list is one of its elements. -/
theorem median_mem {values : List Nat} (hne : values ≠ []) : median values ∈ values := by
  have hperm := List.perm_insertionSort (· ≤ ·) values
  have hlen : values.length / 2 < (values.insertionSort (· ≤ ·)).length := by
    rw [hperm.length_eq]
    have : 0 < values.length := List.length_pos_iff.mpr hne
    omega
  rw [median, List.getElem?_eq_getElem hlen, Option.getD_some]
  exact hperm.subset (List.getElem_mem hlen)

/-! ## Median time past -/

/-- The median time past of a tip-first header list equals that of its first
`medianTimeSpan` headers: headers deeper than the tip's ten nearest ancestors
do not affect it. -/
theorem medianTimePast_take (previous : List BlockHeader) :
    medianTimePast (previous.take medianTimeSpan) = medianTimePast previous := by
  rw [medianTimePast, medianTimePast, List.take_take, Nat.min_self]

/-- Two tip-first header lists that agree on their first `medianTimeSpan`
headers have the same median time past. -/
theorem medianTimePast_eq_of_take_eq {previous previous' : List BlockHeader}
    (h : previous.take medianTimeSpan = previous'.take medianTimeSpan) :
    medianTimePast previous = medianTimePast previous' := by
  rw [← medianTimePast_take previous, h, medianTimePast_take]

/-- The median time past of a nonempty tip-first header list is the
timestamp of one of its first `medianTimeSpan` headers. -/
theorem medianTimePast_mem {previous : List BlockHeader} (hne : previous ≠ []) :
    ∃ header ∈ previous.take medianTimeSpan, medianTimePast previous = header.time.toNat := by
  have hne' : (previous.take medianTimeSpan).map (fun header => header.time.toNat) ≠ [] := by
    cases previous with
    | nil => exact absurd rfl hne
    | cons head tail => simp [medianTimeSpan]
  obtain ⟨header, hmem, heq⟩ := List.mem_map.mp (median_mem hne')
  exact ⟨header, hmem, heq.symm⟩

/-- Putting on top of a tip-first header list a header whose time is greater
than the list's median time past gives a list whose median time past is at
least the old one. -/
theorem medianTimePast_le_cons {previous : List BlockHeader} {header : BlockHeader}
    (hafter : medianTimePast previous < header.time.toNat) :
    medianTimePast previous ≤ medianTimePast (header :: previous) := by
  cases previous with
  | nil => simp [medianTimePast, median]
  | cons first rest =>
    set window := ((first :: rest).take medianTimeSpan).map fun h => h.time.toNat
    set window' := ((header :: first :: rest).take medianTimeSpan).map fun h => h.time.toNat
    have hwindow : window ≠ [] := by simp [window, medianTimeSpan]
    have hwindow' : window' ≠ [] := by simp [window', medianTimeSpan]
    change median window ≤ median window'
    change median window < header.time.toNat at hafter
    set m := median window
    -- The old median bounds the count of smaller timestamps in the old window.
    have hold := (le_median_iff hwindow m).mp le_rfl
    -- The new window is the new timestamp on top of the old window's first ten.
    have hsplit : window' = header.time.toNat ::
        (((first :: rest).take 10).map fun h => h.time.toNat) := by
      simp [window', medianTimeSpan]
    have hsub : (((first :: rest).take 10).map fun h => h.time.toNat).Sublist window := by
      have : (first :: rest).take 10 = ((first :: rest).take medianTimeSpan).take 10 := by
        simp [medianTimeSpan, List.take_take]
      rw [this, List.map_take]
      exact List.take_sublist _ _
    have hlen : window.length ≤ window'.length := by
      simp only [window, window', List.length_map, List.length_take, List.length_cons,
        medianTimeSpan]
      omega
    rw [le_median_iff hwindow' m, hsplit, List.countP_cons]
    have hnot : ¬ header.time.toNat < m := by omega
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have := hsub.countP_le (p := fun x => decide (x < m))
    rw [← hsplit]
    omega

end BtcLean.Consensus
