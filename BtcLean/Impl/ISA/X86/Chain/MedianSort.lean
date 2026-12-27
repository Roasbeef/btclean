import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.TimeMove

/-!
  # The insertion sort in Core's median time on x86-64

  The compiler inlined the insertion sort of `std::sort` into
  `CBlockIndex::GetMedianTimePast`. The array has eleven places and ends at the
  stack guard. Fewer times start at a higher index.

  Checked claims:
  * `rounds`: from the head of the loop the function sorts the rest of the array
    and returns its median.
  * `finish`: from a sorted array the function returns the median.
-/

namespace BtcLean.Impl.ISA.X86.Chain.MedianSort

open BtcLean.Consensus (median)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Times Round Sorted slots closed opened median_slots half_count
  opened_self opened_next sorted_closed slots_closed closed_one shift_three)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {w : Nat → Nat} {lo i h : Nat} {xs : List Nat}

/-- The function has returned the median. -/
abbrev Told (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (v : Nat) : State → Prop :=
  Returned saved ⟨coreAMD64GetMedianTimePastBase, r, f, m, fs⟩ [(r 4 - 4264#64, 4264)] fun q _ =>
    q 0 = BitVec.ofNat 64 v

/-- The frame while the function sorts. The array starts at the index `lo`. -/
structure Frame (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (lo : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked p CoreHeaderAMD64.image heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 152#64
  /-- The start of the array. -/
  u3 : u 3 = r 4 - 152#64 + BitVec.ofNat 64 (8 * lo)
  /-- The number of times. -/
  u5 : u 5 = BitVec.ofNat 64 (11 - lo)
  /-- The end of the array. -/
  u13 : u 13 = r 4 - 64#64
  /-- The direction flag. -/
  df : Forward u
  /-- The caller's register 15. -/
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  /-- The caller's register 14. -/
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  /-- The caller's register 13. -/
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8
  /-- The function changed only its stack. -/
  changes : Changes [(r 4 - 4264#64, 4264)] m heap

set_option maxRecDepth 65536 in
/-- The array is sorted. -/
theorem finish {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m lo u heap) (low : lo < 11)
    (times : Times heap (r 4 - 152#64) w lo 11) (sorted : Sorted w lo 11)
    (perm : (slots w lo 11).Perm xs) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 320#64, u, g, heap, fs⟩
      (Told r f m fs (median xs)) := by
  have value := median_slots sorted perm low
  have few : lo + (11 - lo) / 2 < 11 := by clear * - low; omega
  generalize median xs = v at value ⊢
  obtain ⟨code, u4, u3, u5, u13, df, s15, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getMedianTimePast
  have word := times (lo + (11 - lo) / 2) (Nat.le_add_right _ _) few
  x_run code' 333
  rw [half_count (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))]
  x_run code'
  x_run code'
  x_return
  rw [value]

/-- What the next round needs. -/
abbrev More (p : Permissions) (lib : Library) (fs : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (xs : List Nat) (lo i : Nat) : Prop :=
  ∀ w u g heap, Frame p fs r m lo u heap → Round (r 4 - 152#64) xs lo i w heap →
    u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * i) → u 14 = 8#64 →
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 429#64, u, g, heap, fs⟩
      (Told r f m fs (median xs))

set_option maxRecDepth 65536 in
/-- The end of a round. -/
private theorem next {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m lo u heap) (low : lo < 11)
    (lt : lo ≤ i) (high : i < 11) (round : Round (r 4 - 152#64) xs lo (i + 1) w heap)
    (u12 : u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1))) (u14 : u 14 = 8#64)
    (more : i + 1 < 11 → More p lib fs r f m xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 424#64, u, g, heap, fs⟩
      (Told r f m fs (median xs)) := by
  have frame' := frame
  have finish := fun g => finish (xs := xs) (g := g) (f := f) host link stack top frame low
    round.times
  obtain ⟨code, u4, u3, u5, u13, df, s15, s14, s13, s12, s5, s3, sg, changes⟩ := frame'
  have code' := code .getMedianTimePast
  by_cases last : i = 10
  · subst last
    have same : r 4 - 152#64 + BitVec.ofNat 64 (8 * (10 + 1)) = r 4 - 64#64 := by bv_omega
    rw [same] at u12
    x_run code' 320
    exact finish _ round.sorted round.perm
  · have other : r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1)) ≠ r 4 - 64#64 := by
      clear * - high last
      bv_omega
    simp only [subLiteral, BitVec.add_assoc] at other
    x_run code' 320 429
    exact leads_branch (fun yes => absurd yes other) fun _ =>
      more (by omega) _ _ _ _ frame round u12 u14

set_option maxRecDepth 65536 in
/-- The element `i` goes into the gap at `h`. -/
private theorem place {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m lo u heap) (low : lo < 11)
    (left : lo ≤ h) (right : h ≤ i)
    (high : i < 11) (times : Times heap (r 4 - 152#64) (opened w h i) lo 11)
    (sorted : Sorted (closed w h i (w i)) lo (i + 1)) (perm : (slots w lo 11).Perm xs)
    (small : ∀ j, w j < 2 ^ 32) (u15 : u 15 = BitVec.ofNat 64 (w i))
    (u7 : u 7 = r 4 - 152#64 + BitVec.ofNat 64 (8 * h))
    (u12 : u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1))) (u14 : u 14 = 8#64)
    (more : i + 1 < 11 → More p lib fs r f m xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 484#64, u, g, heap, fs⟩
      (Told r f m fs (median xs)) := by
  have next := fun g heap frame => @next p lib fs m r f (closed w h i (w i)) lo i xs u g heap host
    link stack top frame low (by omega) high
  have stored := times.store (h := h) (v := w i) (by decide) (by omega)
  obtain ⟨code, u4, u3, u5, u13, df, s15, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getMedianTimePast
  have close : h < 11 := by omega
  x_run code' 424
  refine next _ _ ?_ ⟨?_, sorted, (slots_closed left right high).trans perm, ?_⟩ u12 u14 more
  · clear times stored next
    constructor <;> x_fact
  · simp only [subLiteral, BitVec.add_assoc] at stored ⊢
    exact stored
  · intro j
    simp only [closed, opened]
    split_ifs <;> exact small _

set_option maxRecDepth 65536 in
/-- The larger elements move up one by one. -/
private theorem moves {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m lo u heap) (low : lo < 11)
    (left : lo < h) (right : h ≤ i)
    (high : i < 11) (times : Times heap (r 4 - 152#64) (opened w h i) lo 11)
    (sorted : Sorted w lo i) (perm : (slots w lo 11).Perm xs) (small : ∀ j, w j < 2 ^ 32)
    (first : w lo ≤ w i) (above : w i < w (h - 1)) (over : h = i ∨ w i ≤ w h)
    (u15 : u 15 = BitVec.ofNat 64 (w i)) (u2 : u 2 = BitVec.ofNat 64 (w (h - 1)))
    (u0 : u 0 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (h - 1)))
    (u12 : u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1))) (u14 : u 14 = 8#64)
    (more : i + 1 < 11 → More p lib fs r f m xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 464#64, u, g, heap, fs⟩
      (Told r f m fs (median xs)) := by
  induction h generalizing u g heap with
  | zero => omega
  | succ h ih =>
    rw [Nat.add_sub_cancel] at above u2 u0
    have deeper : lo < h := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp left) with lt | rfl
      · exact lt
      · omega
    have stored := times.store (h := h + 1) (v := w h) (by decide) (by omega)
    rw [show (fun j => if j = h + 1 then w h else opened w (h + 1) i j) = opened w h i from
      opened_next (Nat.succ_pos h) right] at stored
    have word := times (h - 1) (by omega) (by omega)
    rw [show opened w (h + 1) i (h - 1) = w (h - 1) from ite_eq_right (by omega)] at word
    obtain ⟨code, u4, u3, u5, u13, df, s15, s14, s13, s12, s5, s3, sg, changes⟩ := frame
    have ⟨guard, guardFixed, keep, _, _⟩ := host
    have code' := code .getMedianTimePast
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
    x_run code' 484
    simp only [up, down] at code ⊢
    have one := small i
    have two := small k
    refine leads_branch (fun less => ?_) fun more' => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at less
      refine ih ?_ (by omega) (by omega) ?_ (by simpa using Int.ofNat_lt.mp less) (.inr ?_)
        ?_ ?_ ?_ ?_ ?_
      · clear stored word ih up down
        constructor <;> x_fact
      · simpa only [subLiteral] using stored
      · exact Nat.le_of_lt above
      all_goals x_fact
      all_goals rw [Nat.add_sub_cancel]
    · rw [toInt_small (by omega), toInt_small (by omega)] at more'
      refine place host link stack top (h := k + 1) (w := w) ?_ low (by omega) (by omega) high ?_
        (sorted_closed sorted (by omega) (by omega) (.inr (by simpa using Int.not_lt.mp more'))
          (.inr (Nat.le_of_lt above))) perm small ?_ ?_ ?_ ?_ more
      · clear stored word ih up down
        constructor <;> x_fact
      · simpa only [subLiteral] using stored
      all_goals x_fact

set_option maxRecDepth 65536 in
/-- The element `i` is not below the first one. -/
theorem upper {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m lo u heap)
    (left : lo < i) (high : i < 11)
    (round : Round (r 4 - 152#64) xs lo i w heap) (first : w lo ≤ w i)
    (u15 : u 15 = BitVec.ofNat 64 (w i))
    (u7 : u 7 = r 4 - 152#64 + BitVec.ofNat 64 (8 * i))
    (u12 : u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1))) (u14 : u 14 = 8#64)
    (more : i + 1 < 11 → More p lib fs r f m xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 448#64, u, g, heap, fs⟩
      (Told r f m fs (median xs)) := by
  obtain ⟨times, sorted, perm, small⟩ := round
  have low : lo < 11 := by omega
  have word := times (i - 1) (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at word
  have same : Times heap (r 4 - 152#64) (opened w (k + 1) (k + 1)) lo 11 := by rwa [opened_self]
  have moves := fun u g frame => @moves p lib fs m r f w lo (k + 1) (k + 1) xs u g heap host link
    stack top frame low left (le_refl _) high same sorted perm small first
  have place := fun u g frame above => @place p lib fs m r f w lo (k + 1) (k + 1) xs u g heap host
    link stack top frame low (by omega) (le_refl _) high same
    (sorted_closed sorted (by omega) (le_refl _) (.inr above) (.inl rfl)) perm small
  have one := small (k + 1)
  have two := small k
  clear times same sorted perm small
  obtain ⟨code, u4, u3, u5, u13, df, s15, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  have code' := code .getMedianTimePast
  have down : BitVec.ofNat 64 (8 * (k + 1 + 1)) + 18446744073709551600#64 =
      BitVec.ofNat 64 (8 * k) := by
    clear * - high
    bv_omega
  x_run code' 464 484
  simp only [down]
  refine leads_branch (fun above => ?_) fun below => ?_
  · rw [toInt_small (by omega), toInt_small (by omega)] at above
    refine place _ _ ?_ (by simpa using above) ?_ ?_ ?_ ?_ more
    · clear place moves word down
      constructor <;> x_fact
    all_goals x_fact
  · rw [toInt_small (by omega), toInt_small (by omega)] at below
    x_run code' 464
    refine moves _ _ ?_ (by simpa using below) (.inl rfl) ?_ ?_ ?_ ?_ ?_ more
    · clear place moves word down
      constructor <;> x_fact
    all_goals x_fact
    all_goals rw [Nat.add_sub_cancel]

set_option maxRecDepth 65536 in
/-- The element `i` is at the start and the larger ones have moved up. -/
private theorem landed {u : Nat → Word} {g : Flags} {heap start : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m lo u heap)
    (left : lo < i) (high : i < 11)
    (round : Round (r 4 - 152#64) xs lo i w start) (first : w i ≤ w lo)
    (times : Times heap (r 4 - 152#64) (closed w lo i (w i)) lo 11)
    (u12 : u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1))) (u14 : u 14 = 8#64)
    (more : i + 1 < 11 → More p lib fs r f m xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 424#64, u, g, heap, fs⟩
      (Told r f m fs (median xs)) := by
  obtain ⟨_, sorted, perm, small⟩ := round
  refine next host link stack top frame (by omega) (by omega) high ⟨times,
    sorted_closed sorted (le_refl _) (by omega) (.inl rfl) (.inr first),
    (slots_closed (le_refl lo) (Nat.le_of_lt left) high).trans perm, fun j => ?_⟩ u12 u14 more
  simp only [closed, opened]
  split_ifs <;> exact small _

set_option maxRecDepth 65536 in
/-- The element `i` is below the first one and there are several before it. -/
private theorem several {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m lo u heap)
    (left : lo < i) (high : i < 11)
    (round : Round (r 4 - 152#64) xs lo i w heap) (first : w i ≤ w lo)
    (u15 : u 15 = BitVec.ofNat 64 (w i)) (u2 : u 2 = BitVec.ofNat 64 (8 * (i - lo)))
    (u7 : u 7 = r 4 - 152#64 + BitVec.ofNat 64 (8 * i))
    (u12 : u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1))) (u14 : u 14 = 8#64)
    (more : i + 1 < 11 → More p lib fs r f m xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 404#64, u, g, heap, fs⟩
      (Told r f m fs (median xs)) := by
  have landed := fun u g next frame => @landed p lib fs m r f w lo i xs u g next heap host link
    stack top frame left high round first
  have low : lo < 11 := by omega
  have times := round.times
  clear round first
  obtain ⟨code, u4, u3, u5, u13, df, s15, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, cover, _⟩ := host
  have code' := code .getMedianTimePast
  have target : r 4 + (18446744073709551464#64 + (BitVec.ofNat 64 (8 * i) +
      (8#64 - BitVec.ofNat 64 (8 * (i - lo))))) =
        r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * (lo + 1))) := by
    clear * - left high
    bv_omega
  x_run code' 421
  rw [target]
  clear target
  simp only [subLiteral] at times
  refine leads_have (fun next => Times next (r 4 + 18446744073709551464#64) w lo 11)
    (times.keep (rs := [(r 4 - 160#64, 8)]) (by region) fun j le lt => clear_cons (by
      clear * - lt
      region) clear_nil) fun times => ?_
  have one := (BitVec.add_assoc (r 4) 18446744073709551464#64
    (BitVec.ofNat 64 (8 * (lo + 1)))).symm
  have two := (BitVec.add_assoc (r 4) 18446744073709551464#64 (BitVec.ofNat 64 (8 * lo))).symm
  x_call leads_moveTimes (b := r 4 + 18446744073709551464#64) (lo := lo) (i := i) (w := w) cover
    with q heap' changes' opened
  have stored := Times.fill (m := heap') (b := r 4 + 18446744073709551464#64) (w := w) (i := i)
    (v := w i) (by decide) low fun j above lt => by
      rw [BitVec.add_assoc]
      exact opened j above lt
  have code' := code .getMedianTimePast
  clear times opened one two
  x_run code' 424
  refine landed _ _ _ ?_ ?_ ?_ ?_ more
  · clear landed stored
    constructor <;> x_fact
  · simpa only [subLiteral, BitVec.add_assoc] using stored
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The element `i` is below the first one. -/
theorem lower {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m lo u heap)
    (left : lo < i) (high : i < 11)
    (round : Round (r 4 - 152#64) xs lo i w heap) (first : w i ≤ w lo)
    (u15 : u 15 = BitVec.ofNat 64 (w i)) (u0 : u 0 = BitVec.ofNat 64 (w lo))
    (u7 : u 7 = r 4 - 152#64 + BitVec.ofNat 64 (8 * i))
    (u12 : u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1))) (u14 : u 14 = 8#64)
    (more : i + 1 < 11 → More p lib fs r f m xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 392#64, u, g, heap, fs⟩
      (Told r f m fs (median xs)) := by
  have landed := fun u g next frame => @landed p lib fs m r f w lo i xs u g next heap host link
    stack top frame left high round first
  have several := fun u g frame => @several p lib fs m r f w lo i xs u g heap host link stack top
    frame left high round first
  have low : lo < 11 := by omega
  have times := round.times
  clear round first
  obtain ⟨code, u4, u3, u5, u13, df, s15, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, cover, _⟩ := host
  have code' := code .getMedianTimePast
  have size : r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * i)) -
      (r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * lo))) =
        BitVec.ofNat 64 (8 * (i - lo)) := by
    clear * - left high
    bv_omega
  x_run code' 404 520
  rw [size]
  refine leads_branch (fun one => ?_) fun _ => ?_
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
    x_run code' 421
    x_run code' 424
    simp only [down] at code ⊢
    refine landed _ _ _ ?_ ?_ ?_ ?_ more
    · clear landed several stored
      constructor <;> x_fact
    · simpa only [subLiteral] using stored
    all_goals x_fact
  · clear landed times
    refine several _ _ ?_ ?_ ?_ ?_ ?_ ?_ more
    · clear several
      constructor <;> x_fact
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- The rounds of the insertion sort. -/
theorem rounds (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (left : lo < i) (high : i < 11) :
    More p lib fs r f m xs lo i := by
  obtain ⟨n, count⟩ : ∃ n, i + n = 11 := ⟨11 - i, by omega⟩
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    intro w u g heap frame round u12 u14
    have more : i + 1 < 11 → More p lib fs r f m xs lo (i + 1) := fun lt =>
      ih (by omega) lt (by omega)
    have lower := fun u g frame => @lower p lib fs m r f w lo i xs u g heap host link stack top
      frame left high round
    have upper := fun u g frame => @upper p lib fs m r f w lo i xs u g heap host link stack top
      frame left high round
    have one := round.times i (by omega) high
    have two := round.times lo (le_refl _) (by omega)
    have small := round.small
    have low := small lo
    have value := small i
    obtain ⟨code, u4, u3, u5, u13, df, s15, s14, s13, s12, s5, s3, sg, changes⟩ := frame
    have ⟨guard, guardFixed, keep, _, _⟩ := host
    have code' := code .getMedianTimePast
    have up : BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := step_up 8 i
    x_run code' 392 448
    simp only [up]
    refine leads_branch (fun less => ?_) fun more' => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at less
      refine lower _ _ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ more
      · clear lower upper one two up
        constructor <;> x_fact
      all_goals x_fact
    · rw [toInt_small (by omega), toInt_small (by omega)] at more'
      refine upper _ _ ?_ (by omega) ?_ ?_ ?_ ?_ more
      · clear lower upper one two up
        constructor <;> x_fact
      all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.MedianSort
