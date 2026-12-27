import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.TimeMove

/-!
  # The insertion sort in Core's median time on RV64

  The compiler inlined the insertion sort of `std::sort` into
  `CBlockIndex::GetMedianTimePast`. The array has eleven places and ends at the
  stack guard. Fewer times start at a higher index.

  Checked claims:
  * `rounds`: from the head of the loop the function sorts the rest of the array
    and returns its median.
  * `finish`: from a sorted array the function returns the median.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.MedianSort

open BtcLean.Consensus (median)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {w : Nat → Nat} {lo i h : Nat} {xs : List Nat}

/-- The function has returned the median. -/
abbrev Told (r : Nat → Word) (m : Memory) (v : Nat) : State → Prop :=
  Returned ⟨coreRV64GetMedianTimePastBase, r, m⟩ [(r 2 - 4272#64, 4272)] fun q _ =>
    q 10 = BitVec.ofNat 64 v

/-- The frame while the function sorts. The array starts at the index `lo`. -/
structure Frame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (lo : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreHeaderRV64.image heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 176#64
  /-- The start of the array. -/
  u8 : u 8 = r 2 - 176#64 + BitVec.ofNat 64 (8 * lo)
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- The number of times. -/
  u19 : u 19 = BitVec.ofNat 64 (11 - lo)
  /-- The end of the array. -/
  u22 : u 22 = r 2 - 88#64
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 88#64) 8 = readLE heap cell 8
  /-- The function changed only its stack. -/
  changes : Changes [(r 2 - 4272#64, 4272)] m heap

set_option maxRecDepth 65536 in
/-- The array is sorted. -/
theorem finish {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (frame : Frame p lib cell r m lo u heap) (low : lo < 11)
    (times : Times heap (r 2 - 176#64) w lo 11) (sorted : Sorted w lo 11)
    (perm : (slots w lo 11).Perm xs) :
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 202#64, u, heap⟩ (Told r m (median xs)) := by
  have value := median_slots sorted perm low
  have few : lo + (11 - lo) / 2 < 11 := by clear * - low; omega
  generalize median xs = v at value ⊢
  obtain ⟨host, code, u2, u8, u18, u19, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23,
    sg, changes⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code' := code .getMedianTimePast
  have word := times (lo + (11 - lo) / 2) (Nat.le_add_right _ _) few
  have middle : (BitVec.ofNat 64 (11 - lo) >>> 63 + BitVec.ofNat 64 (11 - lo)).sshiftRight 1 <<< 3 +
      (r 2 + (18446744073709551440#64 + BitVec.ofNat 64 (8 * lo))) =
        r 2 - 176#64 + BitVec.ofNat 64 (8 * (lo + (11 - lo) / 2)) := by
    rw [half_count (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)), shift_three, Nat.mul_add,
      BitVec.ofNat_add, BitVec.add_comm,
      BitVec.add_assoc]
    simp only [subLiteral, BitVec.add_assoc]
  generalize lo + (11 - lo) / 2 = k at word middle few value
  rv_run code' 224
  rw [middle]
  rv_run code'
  clear word middle
  rv_run code'
  rv_return
  rw [value]

/-- What the next round needs. -/
abbrev More (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (xs : List Nat) (lo i : Nat) : Prop :=
  ∀ w u heap, Frame p lib cell r m lo u heap → Round (r 2 - 176#64) xs lo i w heap →
    u 9 = r 2 - 176#64 + BitVec.ofNat 64 (8 * i) → u 21 = 8#64 →
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 302#64, u, heap⟩ (Told r m (median xs))

set_option maxRecDepth 65536 in
/-- The end of a round, at one of its two copies. -/
private theorem next {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (frame : Frame p lib cell r m lo u heap) (low : lo < 11)
    (lt : lo ≤ i) (high : i < 11) (round : Round (r 2 - 176#64) xs lo (i + 1) w heap)
    (u9 : u 9 = r 2 - 176#64 + BitVec.ofNat 64 (8 * (i + 1))) (u21 : u 21 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m xs lo (i + 1)) :
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 298#64, u, heap⟩ (Told r m (median xs)) ∧
      Leads p lib ⟨coreRV64GetMedianTimePastBase + 346#64, u, heap⟩ (Told r m (median xs)) := by
  have frame' := frame
  have finish := finish (xs := xs) link stack frame low round.times
  obtain ⟨host, code, u2, u8, u18, u19, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23,
    sg, changes⟩ := frame'
  have code' := code .getMedianTimePast
  by_cases last : i = 10
  · subst last
    have same : r 2 - 176#64 + BitVec.ofNat 64 (8 * (10 + 1)) = r 2 - 88#64 := by bv_omega
    rw [same] at u9
    constructor
    · rv_run code' 202
      exact finish round.sorted round.perm
    · rv_run code' 202
      rv_run code' 202
      exact finish round.sorted round.perm
  · have other : r 2 - 176#64 + BitVec.ofNat 64 (8 * (i + 1)) ≠ r 2 - 88#64 := by
      clear * - high last
      bv_omega
    simp only [subLiteral, BitVec.add_assoc] at other
    constructor
    · rv_run code' 302
      exact leads_branch (fun yes => absurd yes other) fun _ =>
        more (by omega) _ _ _ frame round u9 u21
    · rv_run code' 302
      exact leads_branch (fun yes => absurd yes other) fun _ =>
        more (by omega) _ _ _ frame round u9 u21

set_option maxRecDepth 65536 in
/-- The element `i` goes into the gap at `h`. -/
private theorem place {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (frame : Frame p lib cell r m lo u heap) (low : lo < 11) (left : lo ≤ h) (right : h ≤ i)
    (high : i < 11) (times : Times heap (r 2 - 176#64) (opened w h i) lo 11)
    (sorted : Sorted (closed w h i (w i)) lo (i + 1)) (perm : (slots w lo 11).Perm xs)
    (small : ∀ j, w j < 2 ^ 32) (u20 : u 20 = BitVec.ofNat 64 (w i))
    (u13 : u 13 = r 2 - 176#64 + BitVec.ofNat 64 (8 * h))
    (u9 : u 9 = r 2 - 176#64 + BitVec.ofNat 64 (8 * (i + 1))) (u21 : u 21 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m xs lo (i + 1)) :
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 342#64, u, heap⟩ (Told r m (median xs)) := by
  have next := fun heap frame => @next p lib cell m r (closed w h i (w i)) lo i xs u heap link stack
    frame low (by omega) high
  have stored := times.store (h := h) (v := w i) (by decide) (by omega)
  obtain ⟨host, code, u2, u8, u18, u19, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23,
    sg, changes⟩ := frame
  have code' := code .getMedianTimePast
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have close : h < 11 := by omega
  rv_run code' 346
  refine (next _ ?_ ⟨?_, sorted, (slots_closed left right high).trans perm, ?_⟩ u9 u21 more).2
  · clear times stored next
    constructor <;> rv_fact
  · simp only [subLiteral, BitVec.add_assoc] at stored ⊢
    exact stored
  · intro j
    simp only [closed, opened]
    split_ifs <;> exact small _

set_option maxRecDepth 65536 in
/-- The larger elements move up one by one. -/
private theorem moves {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (frame : Frame p lib cell r m lo u heap) (low : lo < 11) (left : lo < h) (right : h ≤ i)
    (high : i < 11) (times : Times heap (r 2 - 176#64) (opened w h i) lo 11)
    (sorted : Sorted w lo i) (perm : (slots w lo 11).Perm xs) (small : ∀ j, w j < 2 ^ 32)
    (first : w lo ≤ w i) (above : w i < w (h - 1)) (over : h = i ∨ w i ≤ w h)
    (u20 : u 20 = BitVec.ofNat 64 (w i)) (u14 : u 14 = BitVec.ofNat 64 (w (h - 1)))
    (u15 : u 15 = r 2 - 176#64 + BitVec.ofNat 64 (8 * (h - 1)))
    (u9 : u 9 = r 2 - 176#64 + BitVec.ofNat 64 (8 * (i + 1))) (u21 : u 21 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m xs lo (i + 1)) :
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 328#64, u, heap⟩ (Told r m (median xs)) := by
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
    obtain ⟨host, code, u2, u8, u18, u19, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22,
      s23, sg, changes⟩ := frame'
    have code' := code .getMedianTimePast
    have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
    have close : h < 10 := by omega
    have pos : 0 < h := by omega
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [Nat.add_sub_cancel] at word
    simp only [subLiteral, BitVec.add_assoc] at word stored
    clear times
    have up : BitVec.ofNat 64 (8 * (k + 1)) + 8#64 = BitVec.ofNat 64 (8 * (k + 1 + 1)) :=
      step_up 8 (k + 1)
    have down : BitVec.ofNat 64 (8 * (k + 1)) + 18446744073709551608#64 =
        BitVec.ofNat 64 (8 * k) := by
      clear * - close
      bv_omega
    rv_run code' 342
    simp only [up, down] at host code ⊢
    have one := small i
    have two := small k
    refine leads_branch (fun less => ?_) fun more' => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at less
      refine ih ?_ (by omega) (by omega) ?_ (by simpa using Int.ofNat_lt.mp less) (.inr ?_)
        ?_ ?_ ?_ ?_ ?_
      · clear stored word ih up down
        constructor <;> rv_fact
      · simpa only [subLiteral] using stored
      · exact Nat.le_of_lt above
      all_goals rv_fact
      all_goals rw [Nat.add_sub_cancel]
    · rw [toInt_small (by omega), toInt_small (by omega)] at more'
      refine place link stack (h := k + 1) (w := w) ?_ low (by omega) (by omega) high ?_
        (sorted_closed sorted (by omega) (by omega) (.inr (by simpa using Int.not_lt.mp more'))
          (.inr (Nat.le_of_lt above))) perm small ?_ ?_ ?_ ?_ more
      · clear stored word ih up down
        constructor <;> rv_fact
      · simpa only [subLiteral] using stored
      all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The element `i` is not below the first one. -/
theorem upper {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (frame : Frame p lib cell r m lo u heap) (left : lo < i) (high : i < 11)
    (round : Round (r 2 - 176#64) xs lo i w heap) (first : w lo ≤ w i)
    (u20 : u 20 = BitVec.ofNat 64 (w i))
    (u13 : u 13 = r 2 - 176#64 + BitVec.ofNat 64 (8 * i))
    (u9 : u 9 = r 2 - 176#64 + BitVec.ofNat 64 (8 * (i + 1))) (u21 : u 21 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m xs lo (i + 1)) :
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 316#64, u, heap⟩ (Told r m (median xs)) := by
  obtain ⟨times, sorted, perm, small⟩ := round
  have low : lo < 11 := by omega
  have word := times (i - 1) (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at word
  have same : Times heap (r 2 - 176#64) (opened w (k + 1) (k + 1)) lo 11 := by rwa [opened_self]
  have moves := fun u frame => @moves p lib cell m r w lo (k + 1) (k + 1) xs u heap link stack frame
    low left (le_refl _) high same sorted perm small first
  have place := fun u frame above => @place p lib cell m r w lo (k + 1) (k + 1) xs u heap link stack
    frame low (by omega) (le_refl _) high same
    (sorted_closed sorted (by omega) (le_refl _) (.inr above) (.inl rfl)) perm small
  have one := small (k + 1)
  have two := small k
  clear times same sorted perm small
  have frame' := frame
  obtain ⟨host, code, u2, u8, u18, u19, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23,
    sg, changes⟩ := frame'
  have code' := code .getMedianTimePast
  have down : BitVec.ofNat 64 (8 * (k + 1 + 1)) + 18446744073709551600#64 =
      BitVec.ofNat 64 (8 * k) := by
    clear * - high
    bv_omega
  rv_run code' 328 342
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
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (moves : lib.Covers (moveLibrary p))
    (frame : Frame p lib cell r m lo u heap) (left : lo < i) (high : i < 11)
    (round : Round (r 2 - 176#64) xs lo i w heap) (first : w i ≤ w lo)
    (u20 : u 20 = BitVec.ofNat 64 (w i))
    (u15 : u 15 = BitVec.ofNat 64 (w lo)) (u13 : u 13 = r 2 - 176#64 + BitVec.ofNat 64 (8 * i))
    (u9 : u 9 = r 2 - 176#64 + BitVec.ofNat 64 (8 * (i + 1))) (u21 : u 21 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m xs lo (i + 1)) :
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 270#64, u, heap⟩ (Told r m (median xs)) := by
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
  have next := fun u heap frame times => @next p lib cell m r (closed w lo i (w i)) lo i xs u heap
    link stack frame low (by omega) high ⟨times, sorted', perm', small'⟩
  clear sorted perm small sorted' perm' small'
  obtain ⟨host, code, u2, u8, u18, u19, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23,
    sg, changes⟩ := frame
  have code' := code .getMedianTimePast
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have size : r 2 + (18446744073709551440#64 + BitVec.ofNat 64 (8 * i)) -
      (r 2 + (18446744073709551440#64 + BitVec.ofNat 64 (8 * lo))) =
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
    simp only [subLiteral, BitVec.add_assoc] at stored
    clear times size value
    rv_run code' 294 298
    rv_run code' 298
    simp only [down] at host code ⊢
    refine (next _ _ ?_ ?_ ?_ ?_ more).1
    · clear next stored
      constructor <;> rv_fact
    · simpa only [subLiteral] using stored
    all_goals rv_fact
  · have target : 8#64 - BitVec.ofNat 64 (8 * (i - lo)) +
        (r 2 + (18446744073709551440#64 + BitVec.ofNat 64 (8 * i))) =
          r 2 + (18446744073709551440#64 + BitVec.ofNat 64 (8 * (lo + 1))) := by
      clear * - left high
      bv_omega
    rv_run code' 294
    rw [target]
    clear size target
    have keep := host.keep
    simp only [subLiteral] at times
    have one := (BitVec.add_assoc (r 2) 18446744073709551440#64
      (BitVec.ofNat 64 (8 * (lo + 1)))).symm
    have two := (BitVec.add_assoc (r 2) 18446744073709551440#64 (BitVec.ofNat 64 (8 * lo))).symm
    rv_call leads_moveTimes (b := r 2 + 18446744073709551440#64) (lo := lo) (i := i) (w := w) moves
      with q heap' changes' opened
    have stored := Times.fill (v := w i) (by decide) low opened
    have code' := code .getMedianTimePast
    clear times opened one two
    rv_run code' 298
    refine (next _ _ ?_ ?_ ?_ ?_ more).1
    · clear next stored
      constructor <;> rv_fact
    · simpa only [subLiteral, BitVec.add_assoc] using stored
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The rounds of the insertion sort. -/
theorem rounds (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (moves : lib.Covers (moveLibrary p)) (left : lo < i) (high : i < 11) :
    More p lib cell r m xs lo i := by
  obtain ⟨n, count⟩ : ∃ n, i + n = 11 := ⟨11 - i, by omega⟩
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    intro w u heap frame round u9 u21
    have more : i + 1 < 11 → More p lib cell r m xs lo (i + 1) := fun lt =>
      ih (by omega) lt (by omega)
    have lower := fun u frame => @lower p lib cell m r w lo i xs u heap link stack moves frame left
      high round
    have upper := fun u frame => @upper p lib cell m r w lo i xs u heap link stack frame left
      high round
    have one := round.times i (by omega) high
    have two := round.times lo (le_refl _) (by omega)
    have small := round.small
    have low := small lo
    have value := small i
    obtain ⟨host, code, u2, u8, u18, u19, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22,
      s23, sg, changes⟩ := frame
    have code' := code .getMedianTimePast
    have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
    have up : BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := step_up 8 i
    rv_run code' 270 316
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

end BtcLean.Impl.ISA.RV64.Chain.MedianSort
