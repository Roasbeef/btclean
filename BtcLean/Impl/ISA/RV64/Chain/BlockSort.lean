import BtcLean.Impl.ISA.RV64.Chain.BlockSort.Frame

/-!
  # The insertion sort for block times in `validation.cpp` on RV64

  The code is that of `CBlockIndex::GetMedianTimePast` with other registers and
  offsets, see `MedianSort`. Here the sort is a function of its own.

  Checked claims:
  * `rounds`: from the head of the loop the function sorts the rest of the array.
  * `finish`: from a sorted array the function returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.BlockSort

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word} {b : Word}
  {w : Nat → Nat} {lo i h : Nat} {xs : List Nat}

/-- The function has returned with the times `xs` in order. -/
abbrev Told (r : Nat → Word) (m : Memory) (b : Word) (lo : Nat) (xs : List Nat) :
    State → Prop :=
  Returned ⟨coreRV64SortBlockTimesBase, r, m⟩ [(b, 88), (r 2 - 4176#64, 4176)] fun _ heap =>
    ∃ w, Times heap b w lo 11 ∧ Sorted w lo 11 ∧ (slots w lo 11).Perm xs

set_option maxRecDepth 65536 in
/-- The array is sorted. -/
theorem finish {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (space : Space p r b) (frame : Frame p lib cell r m b lo u heap)
    (times : Times heap b w lo 11) (sorted : Sorted w lo 11) (perm : (slots w lo 11).Perm xs) :
    Leads p lib ⟨coreRV64SortBlockTimesBase + 174#64, u, heap⟩ (Told r m b lo xs) := by
  obtain ⟨host, code, u2, u9, u18, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg,
    changes⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  obtain ⟨stack, array, gap⟩ := space
  have code' := code .sortBlockTimes
  rv_run code'
  rv_run code'
  rv_return
  exact ⟨w, times, sorted, perm⟩

/-- What the next round needs. -/
abbrev More (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (b : Word) (xs : List Nat) (lo i : Nat) : Prop :=
  ∀ w u heap, Frame p lib cell r m b lo u heap → Round b xs lo i w heap →
    u 19 = b + BitVec.ofNat 64 (8 * i) → u 20 = 8#64 →
    Leads p lib ⟨coreRV64SortBlockTimesBase + 300#64, u, heap⟩ (Told r m b lo xs)

set_option maxRecDepth 65536 in
/-- The end of a round, at one of its two copies. -/
private theorem next {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (space : Space p r b) (frame : Frame p lib cell r m b lo u heap) (lt : lo ≤ i) (high : i < 11)
    (round : Round b xs lo (i + 1) w heap)
    (u19 : u 19 = b + BitVec.ofNat 64 (8 * (i + 1))) (u20 : u 20 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m b xs lo (i + 1)) :
    Leads p lib ⟨coreRV64SortBlockTimesBase + 296#64, u, heap⟩ (Told r m b lo xs) ∧
      Leads p lib ⟨coreRV64SortBlockTimesBase + 342#64, u, heap⟩ (Told r m b lo xs) := by
  have frame' := frame
  have finish := finish (xs := xs) link space frame round.times
  obtain ⟨host, code, u2, u9, u18, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg,
    changes⟩ := frame'
  have code' := code .sortBlockTimes
  have ⟨stack, array, gap⟩ := space
  by_cases last : i = 10
  · subst last
    have same : b + BitVec.ofNat 64 (8 * (10 + 1)) = b + 88#64 := by bv_omega
    rw [same] at u19
    constructor
    · rv_run code' 174
      exact finish round.sorted round.perm
    · rv_run code' 174
      rv_run code' 174
      exact finish round.sorted round.perm
  · have other : b + BitVec.ofNat 64 (8 * (i + 1)) ≠ b + 88#64 := by
      clear * - high last
      bv_omega
    constructor
    · rv_run code' 300
      exact leads_branch (fun yes => absurd yes.symm other) fun _ =>
        more (by omega) _ _ _ frame round u19 u20
    · rv_run code' 300
      exact leads_branch (fun yes => absurd yes.symm other) fun _ =>
        more (by omega) _ _ _ frame round u19 u20

set_option maxRecDepth 65536 in
/-- The element `i` goes into the gap at `h`. -/
private theorem place {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (space : Space p r b) (frame : Frame p lib cell r m b lo u heap)
    (left : lo ≤ h) (right : h ≤ i) (high : i < 11) (times : Times heap b (opened w h i) lo 11)
    (sorted : Sorted (closed w h i (w i)) lo (i + 1)) (perm : (slots w lo 11).Perm xs)
    (small : ∀ j, w j < 2 ^ 32) (u8 : u 8 = BitVec.ofNat 64 (w i))
    (u13 : u 13 = b + BitVec.ofNat 64 (8 * h))
    (u19 : u 19 = b + BitVec.ofNat 64 (8 * (i + 1))) (u20 : u 20 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m b xs lo (i + 1)) :
    Leads p lib ⟨coreRV64SortBlockTimesBase + 340#64, u, heap⟩ (Told r m b lo xs) := by
  have next := fun heap frame => @next p lib cell m r b (closed w h i (w i)) lo i xs u heap link
    space frame (by omega) high
  have stored := times.store (h := h) (v := w i) (by decide) (by omega)
  obtain ⟨host, code, u2, u9, u18, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg,
    changes⟩ := frame
  have code' := code .sortBlockTimes
  have ⟨stack, array, gap⟩ := space
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have close : h < 11 := by omega
  rv_run code' 342
  refine (next _ ?_ ⟨?_, sorted, (slots_closed left right high).trans perm, ?_⟩ u19 u20 more).2
  · clear times stored next
    constructor <;> rv_fact
  · exact stored
  · intro j
    simp only [closed, opened]
    split_ifs <;> exact small _

set_option maxRecDepth 65536 in
/-- The larger elements move up one by one. -/
private theorem moves {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (space : Space p r b) (frame : Frame p lib cell r m b lo u heap) (low : lo < 11)
    (left : lo < h) (right : h ≤ i) (high : i < 11) (times : Times heap b (opened w h i) lo 11)
    (sorted : Sorted w lo i) (perm : (slots w lo 11).Perm xs) (small : ∀ j, w j < 2 ^ 32)
    (first : w lo ≤ w i) (above : w i < w (h - 1)) (over : h = i ∨ w i ≤ w h)
    (u8 : u 8 = BitVec.ofNat 64 (w i)) (u14 : u 14 = BitVec.ofNat 64 (w (h - 1)))
    (u15 : u 15 = b + BitVec.ofNat 64 (8 * (h - 1)))
    (u19 : u 19 = b + BitVec.ofNat 64 (8 * (i + 1))) (u20 : u 20 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m b xs lo (i + 1)) :
    Leads p lib ⟨coreRV64SortBlockTimesBase + 326#64, u, heap⟩ (Told r m b lo xs) := by
  induction h generalizing u heap with
  | zero => omega
  | succ h ih =>
    rw [Nat.add_sub_cancel] at above u14 u15
    have deeper : lo < h := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp left) with lt | rfl
      · exact lt
      · omega
    have stored := times.store (h := h + 1) (v := w h) (by decide) (by omega)
    rw [show (fun j => if j = h + 1 then w h else opened w (h + 1) i j) = opened w h i from
      opened_next (Nat.succ_pos h) right] at stored
    have word := times (h - 1) (by omega) (by omega)
    rw [show opened w (h + 1) i (h - 1) = w (h - 1) from ite_eq_right (by omega)] at word
    have frame' := frame
    obtain ⟨host, code, u2, u9, u18, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg,
      changes⟩ := frame'
    have code' := code .sortBlockTimes
    have ⟨stack, array, gap⟩ := space
    have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
    have close : h < 10 := by omega
    have pos : 0 < h := by omega
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [Nat.add_sub_cancel] at word
    clear times
    have up : BitVec.ofNat 64 (8 * (k + 1)) + 8#64 = BitVec.ofNat 64 (8 * (k + 1 + 1)) :=
      step_up 8 (k + 1)
    have down : BitVec.ofNat 64 (8 * (k + 1)) + 18446744073709551608#64 =
        BitVec.ofNat 64 (8 * k) := by
      clear * - close
      bv_omega
    rv_run code' 340
    simp only [up, down] at host code ⊢
    have one := small i
    have two := small k
    refine leads_branch (fun less => ?_) fun more' => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at less
      refine ih ?_ (by omega) (by omega) ?_ (by simpa using Int.ofNat_lt.mp less) (.inr ?_)
        ?_ ?_ ?_ ?_ ?_
      · clear stored word ih up down
        constructor <;> rv_fact
      · exact stored
      · exact Nat.le_of_lt above
      all_goals rv_fact
      all_goals rw [Nat.add_sub_cancel]
    · rw [toInt_small (by omega), toInt_small (by omega)] at more'
      refine place link space (h := k + 1) (w := w) ?_ (by omega) (by omega) high ?_
        (sorted_closed sorted (by omega) (by omega) (.inr (by simpa using Int.not_lt.mp more'))
          (.inr (Nat.le_of_lt above))) perm small ?_ ?_ ?_ ?_ more
      · clear stored word ih up down
        constructor <;> rv_fact
      · exact stored
      all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The element `i` is not below the first one. -/
theorem upper {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (space : Space p r b) (frame : Frame p lib cell r m b lo u heap) (left : lo < i) (high : i < 11)
    (round : Round b xs lo i w heap) (first : w lo ≤ w i)
    (u8 : u 8 = BitVec.ofNat 64 (w i))
    (u13 : u 13 = b + BitVec.ofNat 64 (8 * i))
    (u19 : u 19 = b + BitVec.ofNat 64 (8 * (i + 1))) (u20 : u 20 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m b xs lo (i + 1)) :
    Leads p lib ⟨coreRV64SortBlockTimesBase + 314#64, u, heap⟩ (Told r m b lo xs) := by
  obtain ⟨times, sorted, perm, small⟩ := round
  have low : lo < 11 := by omega
  have word := times (i - 1) (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at word
  have same : Times heap b (opened w (k + 1) (k + 1)) lo 11 := by rwa [opened_self]
  have moves := fun u frame => @moves p lib cell m r b w lo (k + 1) (k + 1) xs u heap link space
    frame low left (le_refl _) high same sorted perm small first
  have place := fun u frame above => @place p lib cell m r b w lo (k + 1) (k + 1) xs u heap link
    space frame (by omega) (le_refl _) high same
    (sorted_closed sorted (by omega) (le_refl _) (.inr above) (.inl rfl)) perm small
  have one := small (k + 1)
  have two := small k
  clear times same sorted perm small
  have frame' := frame
  obtain ⟨host, code, u2, u9, u18, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg,
    changes⟩ := frame'
  have code' := code .sortBlockTimes
  have ⟨stack, array, gap⟩ := space
  have down : BitVec.ofNat 64 (8 * (k + 1 + 1)) + 18446744073709551600#64 =
      BitVec.ofNat 64 (8 * k) := by
    clear * - high
    bv_omega
  rv_run code' 326 340
  simp only [down]
  refine leads_branch (fun above => ?_) fun below => ?_
  · rw [toInt_small (by omega), toInt_small (by omega)] at above
    refine place _ ?_ (by simpa using above) ?_ ?_ ?_ ?_ more
    · clear place moves word down
      constructor <;> rv_fact
    all_goals rv_fact
  · rw [toInt_small (by omega), toInt_small (by omega)] at below
    refine moves _ ?_ (by simpa using below) (.inl rfl) ?_ ?_ ?_ ?_ ?_ more
    · clear place moves word down
      constructor <;> rv_fact
    all_goals rv_fact
    all_goals rw [Nat.add_sub_cancel]

set_option maxRecDepth 65536 in
/-- The element `i` is below the first one. -/
theorem lower {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (space : Space p r b) (moves : lib.Covers (moveLibrary p))
    (frame : Frame p lib cell r m b lo u heap) (left : lo < i) (high : i < 11)
    (round : Round b xs lo i w heap) (first : w i ≤ w lo)
    (u8 : u 8 = BitVec.ofNat 64 (w i))
    (u15 : u 15 = BitVec.ofNat 64 (w lo)) (u13 : u 13 = b + BitVec.ofNat 64 (8 * i))
    (u19 : u 19 = b + BitVec.ofNat 64 (8 * (i + 1))) (u20 : u 20 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m b xs lo (i + 1)) :
    Leads p lib ⟨coreRV64SortBlockTimesBase + 270#64, u, heap⟩ (Told r m b lo xs) := by
  obtain ⟨times, sorted, perm, small⟩ := round
  have low : lo < 11 := by omega
  have sorted' : Sorted (closed w lo i (w i)) lo (i + 1) :=
    sorted_closed sorted (le_refl _) (by omega) (.inl rfl) (.inr first)
  have perm' := (slots_closed (w := w) (h := lo) (hi := 11) (le_refl lo) (Nat.le_of_lt left)
    high).trans perm
  have small' : ∀ j, closed w lo i (w i) j < 2 ^ 32 := by
    intro j
    simp only [closed, opened]
    split_ifs <;> exact small _
  have next := fun u heap frame times => @next p lib cell m r b (closed w lo i (w i)) lo i xs u heap
    link space frame (by omega) high ⟨times, sorted', perm', small'⟩
  clear sorted perm small sorted' perm' small'
  obtain ⟨host, code, u2, u9, u18, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg,
    changes⟩ := frame
  have code' := code .sortBlockTimes
  have ⟨stack, array, gap⟩ := space
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have size : b + BitVec.ofNat 64 (8 * i) -
      (b + BitVec.ofNat 64 (8 * lo)) =
        BitVec.ofNat 64 (8 * (i - lo)) := by
    clear * - left high
    bv_omega
  rv_run code' 294
  rw [size]
  refine leads_branch (fun one => ?_) fun several => ?_
  · rw [toInt_small (by omega)] at one
    obtain rfl : i = lo + 1 := by
      have : (8#64).toInt = 8 := by decide
      omega
    have value : BitVec.ofNat 64 (8 * (lo + 1 - lo)) = 8#64 := by rw [Nat.add_sub_cancel_left]
    rw [value]
    have down : BitVec.ofNat 64 (8 * (lo + 1 + 1)) + 18446744073709551608#64 =
        BitVec.ofNat 64 (8 * (lo + 1)) := by
      clear * - high
      bv_omega
    have stored := (times.store (h := lo + 1) (v := w lo) (by decide) high).store (h := lo)
      (v := w (lo + 1)) (by decide) low
    rw [closed_one] at stored
    clear times size value
    rv_run code' 294 296
    rv_run code' 296
    simp only [down] at host code ⊢
    refine (next _ _ ?_ ?_ ?_ ?_ more).1
    · clear next stored
      constructor <;> rv_fact
    · exact stored
    all_goals rv_fact
  · have target : 8#64 - BitVec.ofNat 64 (8 * (i - lo)) +
        (b + BitVec.ofNat 64 (8 * i)) =
          b + BitVec.ofNat 64 (8 * (lo + 1)) := by
      clear * - left high
      bv_omega
    rv_run code' 294
    rw [target]
    clear size target
    have keep := host.keep
    rv_call leads_moveTimes (b := b) (lo := lo) (i := i) (w := w) moves
      with q heap' changes' opened
    have stored := Times.fill (v := w i) (by decide) low opened
    have code' := code .sortBlockTimes
    have ⟨stack, array, gap⟩ := space
    clear times opened
    rv_run code' 296
    refine (next _ _ ?_ ?_ ?_ ?_ more).1
    · clear next stored
      constructor <;> rv_fact
    · exact stored
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The rounds of the insertion sort. -/
theorem rounds (link : (r 1).toNat % 2 = 0)
    (space : Space p r b) (moves : lib.Covers (moveLibrary p)) (left : lo < i) (high : i < 11) :
    More p lib cell r m b xs lo i := by
  obtain ⟨n, count⟩ : ∃ n, i + n = 11 := ⟨11 - i, by omega⟩
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    intro w u heap frame round u19 u20
    have more : i + 1 < 11 → More p lib cell r m b xs lo (i + 1) := fun lt =>
      ih (by omega) lt (by omega)
    have lower := fun u frame => @lower p lib cell m r b w lo i xs u heap link space moves frame
      left high round
    have upper := fun u frame => @upper p lib cell m r b w lo i xs u heap link space frame left
      high round
    have one := round.times i (by omega) high
    have two := round.times lo (le_refl _) (by omega)
    have small := round.small
    have low := small lo
    have value := small i
    obtain ⟨host, code, u2, u9, u18, u21, kept, s1, s8, s9, s18, s19, s20, s21, s22, sg,
      changes⟩ := frame
    have code' := code .sortBlockTimes
    have ⟨stack, array, gap⟩ := space
    have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
    have up : BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := step_up 8 i
    rv_run code' 270 314
    simp only [up]
    refine leads_branch (fun less => ?_) fun more' => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at less
      refine lower _ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ more
      · clear lower upper one two up
        constructor <;> rv_fact
      all_goals rv_fact
    · rw [toInt_small (by omega), toInt_small (by omega)] at more'
      refine upper _ ?_ (by omega) ?_ ?_ ?_ ?_ more
      · clear lower upper one two up
        constructor <;> rv_fact
      all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.BlockSort
