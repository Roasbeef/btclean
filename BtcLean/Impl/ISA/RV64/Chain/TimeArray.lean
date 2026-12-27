import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Consensus.Header.MedianTimePast

/-!
  # Insertion sort on an array of block times

  Core copies up to eleven block times into an array on the stack and sorts it.
  The array is described by a function from the index to the value. One round
  of the sort takes the first element behind the sorted part, moves the larger
  elements up and writes the element into the gap.

  Checked claims:
  * `sorted_closed`: a round extends the sorted part.
  * `slots_closed`: a round permutes the array.
  * `median_slots`: the middle element of the sorted array is the median that
    the specification reads.
  * A store and a block move have the effect of the abstract round.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (median)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {w : Nat → Nat} {lo hi h i j k n v : Nat} {m heap : Memory} {b : Word}

/-- The elements from `lo` up to but not including `hi`. -/
def slots (w : Nat → Nat) (lo hi : Nat) : List Nat := (List.range' lo (hi - lo)).map w

/-- The elements from `lo` to `hi` do not decrease. -/
def Sorted (w : Nat → Nat) (lo hi : Nat) : Prop := ∀ j, lo ≤ j → j + 1 < hi → w j ≤ w (j + 1)

/-- The elements from `h` to `i` have moved up by one. -/
def opened (w : Nat → Nat) (h i j : Nat) : Nat := if h < j ∧ j ≤ i then w (j - 1) else w j

/-- The value `v` is in the gap. -/
def closed (w : Nat → Nat) (h i v j : Nat) : Nat := if j = h then v else opened w h i j

/-- Nothing has moved yet. -/
theorem opened_self : opened w i i = w := by
  funext j
  rw [opened, ite_eq_right (by omega)]

/-- One more element moves up. -/
theorem opened_next (pos : 0 < h) (le : h ≤ i) :
    (fun j => if j = h then w (h - 1) else opened w h i j) = opened w (h - 1) i := by
  funext j
  simp only [opened]
  split_ifs <;> first | rfl | omega | skip
  all_goals exact congrArg w (by omega)

/-- A round extends the sorted part. -/
theorem sorted_closed (sorted : Sorted w lo i) (low : lo ≤ h) (high : h ≤ i)
    (left : h = lo ∨ w (h - 1) ≤ w i) (right : h = i ∨ w i ≤ w h) :
    Sorted (closed w h i (w i)) lo (i + 1) := by
  intro j le lt
  have one : ∀ a c, a = c → w a = w c := fun _ _ eq => congrArg w eq
  simp only [closed, opened]
  rcases Nat.lt_trichotomy j h with less | rfl | more
  · by_cases last : j + 1 = h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left last]
      rw [show j = h - 1 by omega]
      exact left.resolve_left (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right last,
        ite_eq_right (by omega)]
      exact sorted j le (by omega)
  · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
    exact right.resolve_left (by omega)
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel]
    have := sorted (j - 1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

/-- The list splits at every index. -/
theorem slots_split (low : lo ≤ k) (high : k ≤ hi) :
    slots w lo hi = slots w lo k ++ slots w k hi := by
  rw [slots, slots, slots, ← List.map_append, show hi - lo = (k - lo) + (hi - k) by omega,
    ← List.range'_append_1, show lo + (k - lo) = k by omega]

/-- One element. -/
theorem slots_one : slots w i (i + 1) = [w i] := by
  rw [slots, Nat.add_sub_cancel_left]
  rfl

/-- The list depends only on the elements in the range. -/
theorem slots_congr {w' : Nat → Nat} (same : ∀ j, lo ≤ j → j < hi → w j = w' j) :
    slots w lo hi = slots w' lo hi := by
  refine List.map_congr_left fun j mem => ?_
  rw [List.mem_range'_1] at mem
  exact same j (by omega) (by omega)

/-- A shifted list. -/
theorem slots_shift : slots (fun j => w (j - 1)) (h + 1) (i + 1) = slots w h i := by
  rw [slots, slots, Nat.add_sub_add_right, Nat.add_comm h 1, ← List.map_add_range', List.map_map]
  refine List.map_congr_left fun j _ => ?_
  change w (1 + j - 1) = w j
  rw [Nat.add_sub_cancel_left]

/-- A round permutes the array. -/
theorem slots_closed (low : lo ≤ h) (high : h ≤ i) (lt : i < hi) :
    (slots (closed w h i (w i)) lo hi).Perm (slots w lo hi) := by
  have one : slots (closed w h i (w i)) lo h = slots w lo h := slots_congr fun j _ _ => by
    rw [closed, ite_eq_right (by omega), opened, ite_eq_right (by omega)]
  have two : slots (closed w h i (w i)) (h + 1) (i + 1) = slots w h i := by
    refine Eq.trans (slots_congr fun j _ _ => ?_) slots_shift
    rw [closed, ite_eq_right (by omega), opened, ite_eq_left (by omega)]
  have three : slots (closed w h i (w i)) (i + 1) hi = slots w (i + 1) hi :=
    slots_congr fun j _ _ => by
      rw [closed, ite_eq_right (by omega), opened, ite_eq_right (by omega)]
  have gap : closed w h i (w i) h = w i := ite_eq_left rfl
  have left : slots (closed w h i (w i)) lo hi =
      slots w lo h ++ (([w i] ++ slots w h i) ++ slots w (i + 1) hi) := by
    rw [slots_split (k := h) low (by omega), one, slots_split (k := i + 1) (lo := h) (by omega) lt,
      three, slots_split (k := h + 1) (hi := i + 1) (by omega) (by omega), two, slots_one, gap]
  have right : slots w lo hi = slots w lo h ++ ((slots w h i ++ [w i]) ++ slots w (i + 1) hi) := by
    rw [slots_split (k := h) low (by omega), slots_split (k := i + 1) (lo := h) (by omega) lt,
      slots_split (k := i) (hi := i + 1) high (by omega), slots_one]
  rw [left, right]
  exact (List.perm_append_comm.append_right _).append_left _

private theorem slots_pairwise (sorted : Sorted w lo hi) : (slots w lo hi).Pairwise (· ≤ ·) := by
  rw [slots, List.pairwise_map]
  refine (List.pairwise_lt_range' (s := lo) (n := hi - lo)).imp_of_mem fun {a c} one two lt => ?_
  rw [List.mem_range'_1] at one two
  obtain ⟨d, rfl⟩ : ∃ d, c = a + d := ⟨c - a, by omega⟩
  clear lt
  induction d with
  | zero => exact le_refl _
  | succ d ih => exact (ih (by omega)).trans (sorted (a + d) (by omega) (by omega))

/-- The element in the middle of the sorted array is the median. -/
theorem median_slots {xs : List Nat} (sorted : Sorted w lo hi) (perm : (slots w lo hi).Perm xs)
    (some : lo < hi) : w (lo + (hi - lo) / 2) = median xs := by
  have size : xs.length = hi - lo := by
    rw [← perm.length_eq, slots, List.length_map, List.length_range']
  have same : slots w lo hi = xs.insertionSort (· ≤ ·) :=
    (perm.trans (List.perm_insertionSort _ xs).symm).eq_of_pairwise
      (fun _ _ _ _ => Nat.le_antisymm) (slots_pairwise sorted)
      (List.pairwise_insertionSort _ xs)
  rw [median, ← same, slots, List.getElem?_map, List.getElem?_range' (by omega), size]
  simp

/-- The array at `b` has the value `w j` at the index `j`. -/
def Times (m : Memory) (b : Word) (w : Nat → Nat) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → readLE m (b + BitVec.ofNat 64 (8 * j)) 8 = BitVec.ofNat 64 (w j)

/-- The array at `b` of eleven places before the round for the element `i`. The
part in front of this element is sorted and the whole is a permutation of the
times `xs`. -/
structure Round (b : Word) (xs : List Nat) (lo i : Nat) (w : Nat → Nat) (m : Memory) : Prop where
  /-- The elements. -/
  times : Times m b w lo 11
  /-- The sorted part. -/
  sorted : Sorted w lo i
  /-- Nothing is lost. -/
  perm : (slots w lo 11).Perm xs
  /-- A time has 32 bits. -/
  small : ∀ j, w j < 2 ^ 32

/-- A store writes one element. -/
theorem Times.store (t : Times m b w lo hi) (small : hi < 2 ^ 32) (lt : h < hi) :
    Times (storeLE 8 m (b + BitVec.ofNat 64 (8 * h)) (BitVec.ofNat 64 v)) b
      (fun j => if j = h then v else w j) lo hi := by
  intro j le less
  by_cases eq : j = h
  · subst eq
    rw [read_eight]
    simp only [↓reduceIte]
  · rw [read_miss (apart_of At.add At.add (by bv_omega) (by bv_omega)), t j le less]
    simp only [eq, ↓reduceIte]

/-- A store into the gap at the start completes the array. -/
theorem Times.fill (small : hi < 2 ^ 32) (lt : lo < hi)
    (t : ∀ j, lo < j → j < hi →
      readLE m (b + BitVec.ofNat 64 (8 * j)) 8 = BitVec.ofNat 64 (opened w lo i j)) :
    Times (storeLE 8 m (b + BitVec.ofNat 64 (8 * lo)) (BitVec.ofNat 64 v)) b (closed w lo i v)
      lo hi := by
  intro j le less
  rw [closed]
  by_cases eq : j = lo
  · subst eq
    rw [read_eight, ite_eq_left rfl]
  · rw [read_miss (apart_of At.add At.add (by bv_omega) (by bv_omega)), t j (by omega) less,
      ite_eq_right eq]

/-- A store in front of the array makes it longer. -/
theorem Times.push (t : Times m b w (h + 1) hi) (small : hi < 2 ^ 32) (lt : h < hi) :
    Times (storeLE 8 m (b + BitVec.ofNat 64 (8 * h)) (BitVec.ofNat 64 (w h))) b w h hi := by
  intro j le less
  by_cases eq : j = h
  · subst eq
    rw [read_eight]
  · rw [read_miss (apart_of At.add At.add (by bv_omega) (by bv_omega)), t j (by omega) less]

/-- Exchanging the first two elements is a round. -/
theorem closed_one : (fun j => if j = lo then v else if j = lo + 1 then w lo else w j) =
    closed w lo (lo + 1) v := by
  funext j
  simp only [closed, opened]
  split_ifs <;> first | rfl | omega | skip
  exact congrArg w (by omega)

/-- Changes elsewhere keep the array. -/
theorem Times.keep {rs : List (Word × Nat)} (t : Times m b w lo hi) (c : Changes rs m heap)
    (clear : ∀ j, lo ≤ j → j < hi → Clear rs (b + BitVec.ofNat 64 (8 * j)) 8) :
    Times heap b w lo hi := fun j le less => by
  rw [read_changes c (clear j le less), t j le less]

/-- A block move of the sorted part opens the gap at its start. -/
theorem Times.move (t : Times m b w lo hi) (small : hi < 2 ^ 32) (le : lo ≤ i) (lt : i < hi)
    (copy : Copy m heap (b + BitVec.ofNat 64 (8 * (lo + 1))) (b + BitVec.ofNat 64 (8 * lo))
      (8 * (i - lo)))
    (rest : ∀ j, i < j → j < hi → readLE heap (b + BitVec.ofNat 64 (8 * j)) 8 =
      readLE m (b + BitVec.ofNat 64 (8 * j)) 8) :
    ∀ j, lo < j → j < hi → readLE heap (b + BitVec.ofNat 64 (8 * j)) 8 =
      BitVec.ofNat 64 (opened w lo i j) := by
  intro j low less
  rw [opened]
  split_ifs with moved
  · rw [read_copy copy At.add At.add (by bv_omega), ← t (j - 1) (by omega) (by omega),
      BitVec.add_assoc]
    congr 2
    bv_omega
  · rw [rest j (by omega) less, t j (by omega) less]

/-- The size of `a` elements. -/
theorem shift_three (a : Nat) : BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (8 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The number of times as a shift of the size. -/
theorem eighth {n : Nat} (small : n < 2 ^ 32) :
    (BitVec.ofNat 64 (8 * n)).sshiftRight 3 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_small (by omega), toInt_small (by omega),
    Int.shiftRight_eq_div_pow]
  omega

/-- Half of the number of elements. -/
theorem half_count (small : n < 2 ^ 32) :
    (BitVec.ofNat 64 n >>> 63 + BitVec.ofNat 64 n).sshiftRight 1 = BitVec.ofNat 64 (n / 2) := by
  have zero : BitVec.ofNat 64 n >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small (by omega)]
    exact Nat.div_eq_of_lt (by omega)
  apply BitVec.eq_of_toInt_eq
  rw [zero, BitVec.zero_add, BitVec.toInt_sshiftRight, toInt_small (by omega),
    toInt_small (by omega), Int.shiftRight_eq_div_pow]
  omega

end BtcLean.Impl.ISA.RV64.Chain
