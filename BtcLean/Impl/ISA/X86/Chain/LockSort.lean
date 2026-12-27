import BtcLean.Impl.ISA.BlockImages.CoreConnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.LockFits
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.LockWords
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.TimeMove

/-!
  # The insertion sort in Core's sequence locks on x86-64

  The compiler inlined the median time past of the previous block into
  `SequenceLocks`, with a copy of the insertion sort of `std::sort`. The code
  is that of `CBlockIndex::GetMedianTimePast` with other registers and offsets,
  see `MedianSort`. Behind the sort the function compares the two locks with
  the height of the block and the median.

  Checked claims:
  * `rounds`: from the head of the loop the function sorts the rest of the array
    and returns the result of the comparison.
  * `finish`: from a sorted array the function returns this result.
-/

namespace BtcLean.Impl.ISA.X86.Chain.LockSort

open BtcLean.Consensus (median evaluateSequenceLocks)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given Times Round Sorted slots closed opened median_slots
  half_count LockFits opened_self opened_next sorted_closed slots_closed closed_one shift_three
  toInt_ofInt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {b : Word} {n y : Nat} {l : Int × Int} {a : Word} {w : Nat → Nat} {lo i h : Nat} {xs : List Nat}

/-- The function has returned the result for a block at the height `y` whose
parent has the median time `v`. The upper bytes of RAX are padding. -/
abbrev Told (r : Nat → Word) (f : Flags) (m : Memory) (fs b : Word) (n y : Nat) (l : Int × Int)
    (v : Nat) : State → Prop :=
  Returned saved ⟨coreAMD64SequenceLocksBase, r, f, m, fs⟩
    [(r 4 - 4584#64, 4584), (b, 4 * n)] fun q _ =>
      (q 0).setWidth 8 = if evaluateSequenceLocks y v l then 1#8 else 0#8

/-- The frame while the function sorts. The array starts at the index `lo`. The
locks are `l`, the block has its entry at `a` and the height `y`. -/
structure Frame (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (b : Word) (n y : Nat)
    (l : Int × Int) (a : Word) (lo : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked p CoreConnectAMD64.image heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 184#64
  /-- The start of the array. -/
  u14 : u 14 = r 4 - 152#64 + BitVec.ofNat 64 (8 * lo)
  /-- The end of the array. -/
  u13 : u 13 = r 4 - 64#64
  /-- The block. -/
  u3 : u 3 = a
  /-- The result for a block below the lock by height. -/
  u12 : (u 12).setWidth 8 = 0#8
  /-- The direction flag. -/
  df : Forward u
  /-- The number of times. -/
  count : readLE heap (r 4 - 184#64) 8 = BitVec.ofNat 64 (11 - lo)
  /-- The lock by height. -/
  low : readLE heap (r 4 - 176#64) 4 = (BitVec.ofInt 32 l.1).setWidth 64
  /-- The lock by time. -/
  late : readLE heap (r 4 - 160#64) 8 = BitVec.ofInt 64 l.2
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
  sg : readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The function changed its stack and the heights. -/
  changes : Changes [(r 4 - 4584#64, 4584), (b, 4 * n)] m heap
  /-- The start of the entry. -/
  links : Given (user p) 8 (a, 28)
  /-- The height of the block. -/
  level : readLE heap (a + 24#64) 4 = BitVec.ofNat 64 y
  /-- The height has 31 bits. -/
  height : y < 2 ^ 31
  /-- The locks are far from an overflow. -/
  fits : LockFits l

set_option maxRecDepth 65536 in
/-- The array is sorted. -/
theorem finish {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m b n y l a lo u heap) (low : lo < 11)
    (times : Times heap (r 4 - 152#64) w lo 11) (sorted : Sorted w lo 11)
    (perm : (slots w lo 11).Perm xs) (small : ∀ j, w j < 2 ^ 32) :
    Leads p lib ⟨coreAMD64SequenceLocksBase + 376#64, u, g, heap, fs⟩
      (Told r f m fs b n y l (median xs)) := by
  have value := median_slots sorted perm low
  have few : lo + (11 - lo) / 2 < 11 := by clear * - low; omega
  have word := times (lo + (11 - lo) / 2) (Nat.le_add_right _ _) few
  have big := small (lo + (11 - lo) / 2)
  have half := half_count (n := 11 - lo) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
  generalize median xs = v at value ⊢
  rw [value] at word big
  obtain ⟨code, u4, u14, u13, u3, u12, df, count, lowLock, late, s15, s14, s13, s12, s5, s3, sg,
    back, changes, links, level, height, fits⟩ := frame
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨blockShown, blockFixed⟩ := links.user
  obtain ⟨lowHeight, lowTime⟩ := fits
  have code' := code .sequenceLocks
  clear times sorted perm small value
  x_run code' 415
  rw [narrow_ofNat, toInt_small32 height, toInt_ofInt32 (by omega) (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · x_run code'
    x_run code'
    x_return
    rw [evaluateSequenceLocks, decide_eq_true yes, BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_setWidth_of_le _ (by decide), u12]
    rfl
  · x_run code' 407
    simp only [half]
    x_run code'
    x_run code'
    x_return
    rw [evaluateSequenceLocks, decide_eq_false no, Bool.false_or, toInt_small (by omega),
      toInt_ofInt (by omega) (by omega), BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_setWidth_of_le _ (by decide), blend_read_8]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Int.not_le]

/-- What the next round needs. -/
abbrev More (p : Permissions) (lib : Library) (fs : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (b : Word) (n y : Nat) (l : Int × Int) (a : Word) (xs : List Nat) (lo i : Nat) : Prop :=
  ∀ w u g heap, Frame p fs r m b n y l a lo u heap → Round (r 4 - 152#64) xs lo i w heap →
    u 5 = r 4 - 152#64 + BitVec.ofNat 64 (8 * i) →
    Leads p lib ⟨coreAMD64SequenceLocksBase + 512#64, u, g, heap, fs⟩
      (Told r f m fs b n y l (median xs))

set_option maxRecDepth 65536 in
/-- The end of a round, at one of its two copies. -/
private theorem next {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m b n y l a lo u heap) (low : lo < 11)
    (lt : lo ≤ i) (high : i < 11) (round : Round (r 4 - 152#64) xs lo (i + 1) w heap)
    (u5 : u 5 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1)))
    (more : i + 1 < 11 → More p lib fs r f m b n y l a xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64SequenceLocksBase + 503#64, u, g, heap, fs⟩
        (Told r f m fs b n y l (median xs)) ∧
      Leads p lib ⟨coreAMD64SequenceLocksBase + 565#64, u, g, heap, fs⟩
        (Told r f m fs b n y l (median xs)) := by
  have frame' := frame
  have finish := fun g sorted => finish (xs := xs) (g := g) (f := f) host link stack top frame low
    round.times sorted round.perm round.small
  obtain ⟨code, u4, u14, u13, u3, u12, df, count, lowLock, late, s15, s14, s13, s12, s5, s3, sg,
    back, changes, links, level, height, fits⟩ := frame'
  have code' := code .sequenceLocks
  by_cases last : i = 10
  · subst last
    have same : r 4 - 152#64 + BitVec.ofNat 64 (8 * (10 + 1)) = r 4 - 64#64 := by bv_omega
    rw [same] at u5
    constructor
    · x_run code' 376
      exact finish _ round.sorted
    · x_run code' 376
      x_run code' 376
      exact finish _ round.sorted
  · have other : r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1)) ≠ r 4 - 64#64 := by
      clear * - high last
      bv_omega
    simp only [subLiteral, BitVec.add_assoc] at other
    constructor
    · x_run code' 376 512
      exact leads_branch (fun yes => absurd yes other) fun _ =>
        more (by omega) _ _ _ _ frame round u5
    · x_run code' 376 512
      exact leads_branch (fun yes => absurd yes other) fun _ =>
        more (by omega) _ _ _ _ frame round u5

set_option maxRecDepth 65536 in
/-- The element `i` goes into the gap at `h`. -/
private theorem place {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m b n y l a lo u heap) (low : lo < 11)
    (left : lo ≤ h) (right : h ≤ i)
    (high : i < 11) (times : Times heap (r 4 - 152#64) (opened w h i) lo 11)
    (sorted : Sorted (closed w h i (w i)) lo (i + 1)) (perm : (slots w lo 11).Perm xs)
    (small : ∀ j, w j < 2 ^ 32) (u15 : u 15 = BitVec.ofNat 64 (w i))
    (u6 : u 6 = r 4 - 152#64 + BitVec.ofNat 64 (8 * h))
    (u5 : u 5 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1)))
    (more : i + 1 < 11 → More p lib fs r f m b n y l a xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64SequenceLocksBase + 500#64, u, g, heap, fs⟩
      (Told r f m fs b n y l (median xs)) := by
  have next := fun g heap frame => @next p lib fs m r f b n y l a (closed w h i (w i)) lo i xs u g
    heap host link stack top frame low (by omega) high
  have stored := times.store (h := h) (v := w i) (by decide) (by omega)
  obtain ⟨code, u4, u14, u13, u3, u12, df, count, lowLock, late, s15, s14, s13, s12, s5, s3, sg,
    back, changes, links, level, height, fits⟩ := frame
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨blockShown, blockFixed⟩ := links.user
  have code' := code .sequenceLocks
  have close : h < 11 := by omega
  x_run code' 503
  refine (next _ _ ?_ ⟨?_, sorted, (slots_closed left right high).trans perm, ?_⟩ u5 more).1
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
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m b n y l a lo u heap) (low : lo < 11)
    (left : lo < h) (right : h ≤ i)
    (high : i < 11) (times : Times heap (r 4 - 152#64) (opened w h i) lo 11)
    (sorted : Sorted w lo i) (perm : (slots w lo 11).Perm xs) (small : ∀ j, w j < 2 ^ 32)
    (first : w lo ≤ w i) (above : w i < w (h - 1)) (over : h = i ∨ w i ≤ w h)
    (u15 : u 15 = BitVec.ofNat 64 (w i)) (u2 : u 2 = BitVec.ofNat 64 (w (h - 1)))
    (u0 : u 0 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (h - 1)))
    (u5 : u 5 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1)))
    (more : i + 1 < 11 → More p lib fs r f m b n y l a xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64SequenceLocksBase + 480#64, u, g, heap, fs⟩
      (Told r f m fs b n y l (median xs)) := by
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
    obtain ⟨code, u4, u14, u13, u3, u12, df, count, lowLock, late, s15, s14, s13, s12, s5, s3, sg,
      back, changes, links, level, height, fits⟩ := frame
    have ⟨guard, guardFixed, keep, _, _⟩ := host
    have ⟨blockShown, blockFixed⟩ := links.user
    have code' := code .sequenceLocks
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
    x_run code' 500
    simp only [up, down] at code ⊢
    have one := small i
    have two := small k
    refine leads_branch (fun less => ?_) fun more' => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at less
      refine ih ?_ (by omega) (by omega) ?_ (by simpa using Int.ofNat_lt.mp less) (.inr ?_)
        ?_ ?_ ?_ ?_
      · clear stored word ih up down
        constructor <;> x_fact
      · simpa only [subLiteral] using stored
      · exact Nat.le_of_lt above
      all_goals x_fact
      all_goals rw [Nat.add_sub_cancel]
    · rw [toInt_small (by omega), toInt_small (by omega)] at more'
      refine place host link stack top (h := k + 1) (w := w) ?_ low (by omega) (by omega) high ?_
        (sorted_closed sorted (by omega) (by omega) (.inr (by simpa using Int.not_lt.mp more'))
          (.inr (Nat.le_of_lt above))) perm small ?_ ?_ ?_ more
      · clear stored word ih up down
        constructor <;> x_fact
      · simpa only [subLiteral] using stored
      all_goals x_fact

set_option maxRecDepth 65536 in
/-- The element `i` is not below the first one. -/
theorem upper {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m b n y l a lo u heap)
    (left : lo < i) (high : i < 11)
    (round : Round (r 4 - 152#64) xs lo i w heap) (first : w lo ≤ w i)
    (u15 : u 15 = BitVec.ofNat 64 (w i))
    (u6 : u 6 = r 4 - 152#64 + BitVec.ofNat 64 (8 * i))
    (u5 : u 5 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1)))
    (more : i + 1 < 11 → More p lib fs r f m b n y l a xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64SequenceLocksBase + 464#64, u, g, heap, fs⟩
      (Told r f m fs b n y l (median xs)) := by
  obtain ⟨times, sorted, perm, small⟩ := round
  have low : lo < 11 := by omega
  have word := times (i - 1) (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at word
  have same : Times heap (r 4 - 152#64) (opened w (k + 1) (k + 1)) lo 11 := by rwa [opened_self]
  have moves := fun u g frame => @moves p lib fs m r f b n y l a w lo (k + 1) (k + 1) xs u g heap
    host link stack top frame low left (le_refl _) high same sorted perm small first
  have place := fun u g frame above => @place p lib fs m r f b n y l a w lo (k + 1) (k + 1) xs u g
    heap host link stack top frame low (by omega) (le_refl _) high same
    (sorted_closed sorted (by omega) (le_refl _) (.inr above) (.inl rfl)) perm small
  have one := small (k + 1)
  have two := small k
  clear times same sorted perm small
  obtain ⟨code, u4, u14, u13, u3, u12, df, count, lowLock, late, s15, s14, s13, s12, s5, s3, sg,
    back, changes, links, level, height, fits⟩ := frame
  have code' := code .sequenceLocks
  have down : BitVec.ofNat 64 (8 * (k + 1 + 1)) + 18446744073709551600#64 =
      BitVec.ofNat 64 (8 * k) := by
    clear * - high
    bv_omega
  x_run code' 480 500
  simp only [down]
  refine leads_branch (fun above => ?_) fun below => ?_
  · rw [toInt_small (by omega), toInt_small (by omega)] at above
    refine place _ _ ?_ (by simpa using above) ?_ ?_ ?_ more
    · clear place moves word down
      constructor <;> x_fact
    all_goals x_fact
  · rw [toInt_small (by omega), toInt_small (by omega)] at below
    x_run code' 480
    refine moves _ _ ?_ (by simpa using below) (.inl rfl) ?_ ?_ ?_ ?_ more
    · clear place moves word down
      constructor <;> x_fact
    all_goals x_fact
    all_goals rw [Nat.add_sub_cancel]

set_option maxRecDepth 65536 in
/-- The element `i` is at the start and the larger ones have moved up. -/
private theorem landed {u : Nat → Word} {g : Flags} {heap start : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m b n y l a lo u heap)
    (left : lo < i) (high : i < 11)
    (round : Round (r 4 - 152#64) xs lo i w start) (first : w i ≤ w lo)
    (times : Times heap (r 4 - 152#64) (closed w lo i (w i)) lo 11)
    (u5 : u 5 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1)))
    (more : i + 1 < 11 → More p lib fs r f m b n y l a xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64SequenceLocksBase + 565#64, u, g, heap, fs⟩
      (Told r f m fs b n y l (median xs)) := by
  obtain ⟨_, sorted, perm, small⟩ := round
  refine (next host link stack top frame (by omega) (by omega) high ⟨times,
    sorted_closed sorted (le_refl _) (by omega) (.inl rfl) (.inr first),
    (slots_closed (le_refl lo) (Nat.le_of_lt left) high).trans perm, fun j => ?_⟩ u5 more).2
  simp only [closed, opened]
  split_ifs <;> exact small _

set_option maxRecDepth 65536 in
/-- The element `i` is below the first one and there are several before it. -/
private theorem several {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m b n y l a lo u heap)
    (left : lo < i) (high : i < 11)
    (round : Round (r 4 - 152#64) xs lo i w heap) (first : w i ≤ w lo)
    (u15 : u 15 = BitVec.ofNat 64 (w i)) (u2 : u 2 = BitVec.ofNat 64 (8 * (i - lo)))
    (u6 : u 6 = r 4 - 152#64 + BitVec.ofNat 64 (8 * i))
    (u5 : u 5 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1)))
    (more : i + 1 < 11 → More p lib fs r f m b n y l a xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64SequenceLocksBase + 543#64, u, g, heap, fs⟩
      (Told r f m fs b n y l (median xs)) := by
  have landed := fun u g next frame => @landed p lib fs m r f b n y l a w lo i xs u g next heap
    host link stack top frame left high round first
  have low : lo < 11 := by omega
  have times := round.times
  clear round first
  obtain ⟨code, u4, u14, u13, u3, u12, df, count, lowLock, late, s15, s14, s13, s12, s5, s3, sg,
    back, changes, links, level, height, fits⟩ := frame
  have ⟨guard, guardFixed, keep, cover, _⟩ := host
  have ⟨blockShown, blockFixed⟩ := links.user
  have code' := code .sequenceLocks
  have target : 8#64 - BitVec.ofNat 64 (8 * (i - lo)) +
      (r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * i))) =
        r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * (lo + 1))) := by
    clear * - left high
    bv_omega
  x_run code' 562
  rw [target]
  clear target
  simp only [subLiteral] at times
  refine leads_have (fun next => Times next (r 4 + 18446744073709551464#64) w lo 11)
    (times.keep (rs := [(r 4 - 192#64, 8)]) (by region) fun j le lt => clear_cons (by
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
  have code' := code .sequenceLocks
  clear times opened one two
  x_run code' 565
  refine landed _ _ _ ?_ ?_ ?_ more
  · clear landed stored
    constructor <;> x_fact
  · simpa only [subLiteral, BitVec.add_assoc] using stored
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The element `i` is below the first one. -/
theorem lower {u : Nat → Word} {g : Flags} {heap : Memory} (host : Host p lib fs)
    (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (frame : Frame p fs r m b n y l a lo u heap)
    (left : lo < i) (high : i < 11)
    (round : Round (r 4 - 152#64) xs lo i w heap) (first : w i ≤ w lo)
    (u15 : u 15 = BitVec.ofNat 64 (w i)) (u0 : u 0 = BitVec.ofNat 64 (w lo))
    (u6 : u 6 = r 4 - 152#64 + BitVec.ofNat 64 (8 * i))
    (u5 : u 5 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (i + 1)))
    (more : i + 1 < 11 → More p lib fs r f m b n y l a xs lo (i + 1)) :
    Leads p lib ⟨coreAMD64SequenceLocksBase + 531#64, u, g, heap, fs⟩
      (Told r f m fs b n y l (median xs)) := by
  have landed := fun u g next frame => @landed p lib fs m r f b n y l a w lo i xs u g next heap
    host link stack top frame left high round first
  have several := fun u g frame => @several p lib fs m r f b n y l a w lo i xs u g heap host link
    stack top frame left high round first
  have low : lo < 11 := by omega
  have times := round.times
  clear round first
  obtain ⟨code, u4, u14, u13, u3, u12, df, count, lowLock, late, s15, s14, s13, s12, s5, s3, sg,
    back, changes, links, level, height, fits⟩ := frame
  have ⟨guard, guardFixed, keep, cover, _⟩ := host
  have ⟨blockShown, blockFixed⟩ := links.user
  have code' := code .sequenceLocks
  have size : r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * i)) -
      (r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * lo))) =
        BitVec.ofNat 64 (8 * (i - lo)) := by
    clear * - left high
    bv_omega
  x_run code' 543 615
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
    x_run code' 562
    x_run code' 565
    simp only [down] at code ⊢
    refine landed _ _ _ ?_ ?_ ?_ more
    · clear landed several stored
      constructor <;> x_fact
    · simpa only [subLiteral] using stored
    all_goals x_fact
  · clear landed times
    refine several _ _ ?_ ?_ ?_ ?_ ?_ more
    · clear several
      constructor <;> x_fact
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- The rounds of the insertion sort. -/
theorem rounds (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (left : lo < i) (high : i < 11) :
    More p lib fs r f m b n y l a xs lo i := by
  obtain ⟨k, count⟩ : ∃ k, i + k = 11 := ⟨11 - i, by omega⟩
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    intro w u g heap frame round u5
    have more : i + 1 < 11 → More p lib fs r f m b n y l a xs lo (i + 1) := fun lt =>
      ih (by omega) lt (by omega)
    have lower := fun u g frame => @lower p lib fs m r f b n y l a w lo i xs u g heap host link
      stack top frame left high round
    have upper := fun u g frame => @upper p lib fs m r f b n y l a w lo i xs u g heap host link
      stack top frame left high round
    have one := round.times i (by omega) high
    have two := round.times lo (le_refl _) (by omega)
    have small := round.small
    have low := small lo
    have value := small i
    obtain ⟨code, u4, u14, u13, u3, u12, df, count, lowLock, late, s15, s14, s13, s12, s5, s3, sg,
      back, changes, links, level, height, fits⟩ := frame
    have ⟨guard, guardFixed, keep, _, _⟩ := host
    have code' := code .sequenceLocks
    have up : BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := step_up 8 i
    x_run code' 531 464
    simp only [up]
    refine leads_branch (fun above => ?_) fun below => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at above
      refine upper _ _ ?_ (by omega) ?_ ?_ ?_ more
      · clear lower upper one two up
        constructor <;> x_fact
      all_goals x_fact
    · rw [toInt_small (by omega), toInt_small (by omega)] at below
      refine lower _ _ ?_ (by omega) ?_ ?_ ?_ ?_ more
      · clear lower upper one two up
        constructor <;> x_fact
      all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.LockSort
