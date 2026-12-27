import BtcLean.Impl.ISA.RV64.Chain.TimeMove
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64

/-!
  # The insertion sort in Core's sequence locks on RV64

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

namespace BtcLean.Impl.ISA.RV64.Chain.LockSort

open BtcLean.Consensus (median evaluateSequenceLocks)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {b : Word} {n g : Nat} {l : Int × Int} {a : Word} {w : Nat → Nat} {lo i h : Nat} {xs : List Nat}

/-- The function has returned the result for a block at the height `g` whose
parent has the median time `v`. -/
abbrev Told (r : Nat → Word) (m : Memory) (b : Word) (n g : Nat) (l : Int × Int) (v : Nat) :
    State → Prop :=
  Returned ⟨coreRV64SequenceLocksBase, r, m⟩ [(r 2 - 4688#64, 4688), (b, 4 * n)] fun q _ =>
    q 10 = if evaluateSequenceLocks g v l then 1#64 else 0#64

/-- The frame while the function sorts. The array starts at the index `lo`. The
locks are `l`, the block has its entry at `a` and the height `g`. -/
structure Frame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (b : Word) (n g : Nat) (l : Int × Int) (a : Word) (lo : Nat) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreConnectRV64.image heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 208#64
  /-- The start of the array. -/
  u8 : u 8 = r 2 - 192#64 + BitVec.ofNat 64 (8 * lo)
  /-- The lock by height. -/
  u18 : u 18 = BitVec.ofInt 64 l.1
  /-- The block. -/
  u19 : u 19 = a
  /-- The lock by time. -/
  u20 : u 20 = BitVec.ofInt 64 l.2
  /-- The address of the guard. -/
  u21 : u 21 = cell
  /-- The number of times. -/
  u22 : u 22 = BitVec.ofNat 64 (11 - lo)
  /-- The end of the array. -/
  u25 : u 25 = r 2 - 104#64
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 27] u r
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
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The caller's register 26. -/
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 104#64) 8 = readLE heap cell 8
  /-- The function changed its stack and the heights. -/
  changes : Changes [(r 2 - 4688#64, 4688), (b, 4 * n)] m heap
  /-- The start of the entry. -/
  links : Given p 8 (a, 28)
  /-- The height of the block. -/
  level : readLE heap (a + 24#64) 4 = BitVec.ofNat 64 g
  /-- The height has 31 bits. -/
  height : g < 2 ^ 31
  /-- The locks are far from an overflow. -/
  fits : LockFits l

set_option maxRecDepth 65536 in
/-- The array is sorted. -/
theorem finish {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688))
    (frame : Frame p lib cell r m b n g l a lo u heap) (low : lo < 11)
    (times : Times heap (r 2 - 192#64) w lo 11) (sorted : Sorted w lo 11)
    (perm : (slots w lo 11).Perm xs) (small : ∀ j, w j < 2 ^ 32) :
    Leads p lib ⟨coreRV64SequenceLocksBase + 232#64, u, heap⟩ (Told r m b n g l (median xs)) := by
  have value := median_slots sorted perm low
  have few : lo + (11 - lo) / 2 < 11 := by clear * - low; omega
  generalize median xs = v at value ⊢
  obtain ⟨host, code, u2, u8, u18, u19, u20, u21, u22, u25, kept, s1, s8, s9, s18, s19, s20, s21,
    s22, s23, s24, s25, s26, sg, changes, links, level, height, fits⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  obtain ⟨blockShown, blockFixed⟩ := links
  obtain ⟨lowHeight, lowTime⟩ := fits
  have code' := code .sequenceLocks
  have word := times (lo + (11 - lo) / 2) (Nat.le_add_right _ _) few
  have middle : (BitVec.ofNat 64 (11 - lo) >>> 63 + BitVec.ofNat 64 (11 - lo)).sshiftRight 1 <<< 3 +
      (r 2 + (18446744073709551424#64 + BitVec.ofNat 64 (8 * lo))) =
        r 2 - 192#64 + BitVec.ofNat 64 (8 * (lo + (11 - lo) / 2)) := by
    rw [half_count (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)), shift_three, Nat.mul_add,
      BitVec.ofNat_add, BitVec.add_comm,
      BitVec.add_assoc]
    simp only [subLiteral, BitVec.add_assoc]
  have big := small (lo + (11 - lo) / 2)
  generalize lo + (11 - lo) / 2 = k at word middle few value big
  clear times sorted perm small
  rv_run code'
  rw [narrow_ofNat, signed_small height, toInt_small (by omega),
    toInt_ofInt (by omega) (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rv_run code'
    rv_run code'
    rv_return
    rw [evaluateSequenceLocks, decide_eq_true yes]
    rfl
  · rv_run code' 254
    rw [middle]
    rv_run code'
    clear word middle
    rv_run code'
    rv_return
    rw [value] at big ⊢
    rw [evaluateSequenceLocks, decide_eq_false no, Bool.false_or, toInt_small (by omega),
      toInt_ofInt (by omega) (by omega)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Int.not_le]

/-- What the next round needs. -/
abbrev More (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (b : Word) (n g : Nat) (l : Int × Int) (a : Word) (xs : List Nat) (lo i : Nat) : Prop :=
  ∀ w u heap, Frame p lib cell r m b n g l a lo u heap → Round (r 2 - 192#64) xs lo i w heap →
    u 9 = r 2 - 192#64 + BitVec.ofNat 64 (8 * i) → u 24 = 8#64 →
    Leads p lib ⟨coreRV64SequenceLocksBase + 352#64, u, heap⟩ (Told r m b n g l (median xs))

set_option maxRecDepth 65536 in
/-- The end of a round, at one of its two copies. -/
private theorem next {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688))
    (frame : Frame p lib cell r m b n g l a lo u heap) (low : lo < 11)
    (lt : lo ≤ i) (high : i < 11) (round : Round (r 2 - 192#64) xs lo (i + 1) w heap)
    (u9 : u 9 = r 2 - 192#64 + BitVec.ofNat 64 (8 * (i + 1))) (u24 : u 24 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m b n g l a xs lo (i + 1)) :
    Leads p lib ⟨coreRV64SequenceLocksBase + 348#64, u, heap⟩ (Told r m b n g l (median xs)) ∧
      Leads p lib ⟨coreRV64SequenceLocksBase + 396#64, u, heap⟩ (Told r m b n g l (median xs)) := by
  have frame' := frame
  have finish := fun sorted perm =>
    finish (xs := xs) link stack frame low round.times sorted perm round.small
  obtain ⟨host, code, u2, u8, u18, u19, u20, u21, u22, u25, kept, s1, s8, s9, s18, s19, s20, s21,
    s22, s23, s24, s25, s26, sg, changes, links, level, height, fits⟩ := frame'
  have code' := code .sequenceLocks
  by_cases last : i = 10
  · subst last
    have same : r 2 - 192#64 + BitVec.ofNat 64 (8 * (10 + 1)) = r 2 - 104#64 := by bv_omega
    rw [same] at u9
    constructor
    · rv_run code' 232
      exact finish round.sorted round.perm
    · rv_run code' 232
      rv_run code' 232
      exact finish round.sorted round.perm
  · have other : r 2 - 192#64 + BitVec.ofNat 64 (8 * (i + 1)) ≠ r 2 - 104#64 := by
      clear * - high last
      bv_omega
    simp only [subLiteral, BitVec.add_assoc] at other
    constructor
    · rv_run code' 352
      exact leads_branch (fun yes => absurd yes other) fun _ =>
        more (by omega) _ _ _ frame round u9 u24
    · rv_run code' 352
      exact leads_branch (fun yes => absurd yes other) fun _ =>
        more (by omega) _ _ _ frame round u9 u24

set_option maxRecDepth 65536 in
/-- The element `i` goes into the gap at `h`. -/
private theorem place {u : Nat → Word} {heap : Memory} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688))
    (frame : Frame p lib cell r m b n g l a lo u heap) (low : lo < 11) (left : lo ≤ h)
    (right : h ≤ i)
    (high : i < 11) (times : Times heap (r 2 - 192#64) (opened w h i) lo 11)
    (sorted : Sorted (closed w h i (w i)) lo (i + 1)) (perm : (slots w lo 11).Perm xs)
    (small : ∀ j, w j < 2 ^ 32) (u23 : u 23 = BitVec.ofNat 64 (w i))
    (u13 : u 13 = r 2 - 192#64 + BitVec.ofNat 64 (8 * h))
    (u9 : u 9 = r 2 - 192#64 + BitVec.ofNat 64 (8 * (i + 1))) (u24 : u 24 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m b n g l a xs lo (i + 1)) :
    Leads p lib ⟨coreRV64SequenceLocksBase + 392#64, u, heap⟩ (Told r m b n g l (median xs)) := by
  have next := fun heap frame => @next p lib cell m r b n g l a
      (closed w h i (w i)) lo i xs u heap link stack
    frame low (by omega) high
  have stored := times.store (h := h) (v := w i) (by decide) (by omega)
  obtain ⟨host, code, u2, u8, u18, u19, u20, u21, u22, u25, kept, s1, s8, s9, s18, s19, s20, s21,
    s22, s23, s24, s25, s26, sg, changes, links, level, height, fits⟩ := frame
  have code' := code .sequenceLocks
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have ⟨blockShown, blockFixed⟩ := links
  have close : h < 11 := by omega
  rv_run code' 396
  refine (next _ ?_ ⟨?_, sorted, (slots_closed left right high).trans perm, ?_⟩ u9 u24 more).2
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
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688))
    (frame : Frame p lib cell r m b n g l a lo u heap) (low : lo < 11) (left : lo < h)
    (right : h ≤ i)
    (high : i < 11) (times : Times heap (r 2 - 192#64) (opened w h i) lo 11)
    (sorted : Sorted w lo i) (perm : (slots w lo 11).Perm xs) (small : ∀ j, w j < 2 ^ 32)
    (first : w lo ≤ w i) (above : w i < w (h - 1)) (over : h = i ∨ w i ≤ w h)
    (u23 : u 23 = BitVec.ofNat 64 (w i)) (u14 : u 14 = BitVec.ofNat 64 (w (h - 1)))
    (u15 : u 15 = r 2 - 192#64 + BitVec.ofNat 64 (8 * (h - 1)))
    (u9 : u 9 = r 2 - 192#64 + BitVec.ofNat 64 (8 * (i + 1))) (u24 : u 24 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m b n g l a xs lo (i + 1)) :
    Leads p lib ⟨coreRV64SequenceLocksBase + 378#64, u, heap⟩ (Told r m b n g l (median xs)) := by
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
    obtain ⟨host, code, u2, u8, u18, u19, u20, u21, u22, u25, kept, s1, s8, s9, s18, s19, s20,
      s21, s22, s23, s24, s25, s26, sg, changes, links, level, height, fits⟩ := frame'
    have code' := code .sequenceLocks
    have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
    have ⟨blockShown, blockFixed⟩ := links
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
    rv_run code' 392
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
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688))
    (frame : Frame p lib cell r m b n g l a lo u heap) (left : lo < i) (high : i < 11)
    (round : Round (r 2 - 192#64) xs lo i w heap) (first : w lo ≤ w i)
    (u23 : u 23 = BitVec.ofNat 64 (w i))
    (u13 : u 13 = r 2 - 192#64 + BitVec.ofNat 64 (8 * i))
    (u9 : u 9 = r 2 - 192#64 + BitVec.ofNat 64 (8 * (i + 1))) (u24 : u 24 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m b n g l a xs lo (i + 1)) :
    Leads p lib ⟨coreRV64SequenceLocksBase + 366#64, u, heap⟩ (Told r m b n g l (median xs)) := by
  obtain ⟨times, sorted, perm, small⟩ := round
  have low : lo < 11 := by omega
  have word := times (i - 1) (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at word
  have same : Times heap (r 2 - 192#64) (opened w (k + 1) (k + 1)) lo 11 := by rwa [opened_self]
  have moves := fun u frame => @moves p lib cell m r b n g l a w lo (k + 1)
      (k + 1) xs u heap link stack frame
    low left (le_refl _) high same sorted perm small first
  have place := fun u frame above => @place p lib cell m r b n g l a w lo (k + 1)
      (k + 1) xs u heap link stack
    frame low (by omega) (le_refl _) high same
    (sorted_closed sorted (by omega) (le_refl _) (.inr above) (.inl rfl)) perm small
  have one := small (k + 1)
  have two := small k
  clear times same sorted perm small
  have frame' := frame
  obtain ⟨host, code, u2, u8, u18, u19, u20, u21, u22, u25, kept, s1, s8, s9, s18, s19, s20, s21,
    s22, s23, s24, s25, s26, sg, changes, links, level, height, fits⟩ := frame'
  have code' := code .sequenceLocks
  have down : BitVec.ofNat 64 (8 * (k + 1 + 1)) + 18446744073709551600#64 =
      BitVec.ofNat 64 (8 * k) := by
    clear * - high
    bv_omega
  rv_run code' 378 392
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
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688))
    (moves : lib.Covers (moveLibrary p))
    (frame : Frame p lib cell r m b n g l a lo u heap) (left : lo < i) (high : i < 11)
    (round : Round (r 2 - 192#64) xs lo i w heap) (first : w i ≤ w lo)
    (u23 : u 23 = BitVec.ofNat 64 (w i))
    (u15 : u 15 = BitVec.ofNat 64 (w lo)) (u13 : u 13 = r 2 - 192#64 + BitVec.ofNat 64 (8 * i))
    (u9 : u 9 = r 2 - 192#64 + BitVec.ofNat 64 (8 * (i + 1))) (u24 : u 24 = 8#64)
    (more : i + 1 < 11 → More p lib cell r m b n g l a xs lo (i + 1)) :
    Leads p lib ⟨coreRV64SequenceLocksBase + 320#64, u, heap⟩ (Told r m b n g l (median xs)) := by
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
  have next := fun u heap frame times => @next p lib cell m r b n g l a
      (closed w lo i (w i)) lo i xs u heap
    link stack frame low (by omega) high ⟨times, sorted', perm', small'⟩
  clear sorted perm small sorted' perm' small'
  obtain ⟨host, code, u2, u8, u18, u19, u20, u21, u22, u25, kept, s1, s8, s9, s18, s19, s20, s21,
    s22, s23, s24, s25, s26, sg, changes, links, level, height, fits⟩ := frame
  have code' := code .sequenceLocks
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have ⟨blockShown, blockFixed⟩ := links
  have size : r 2 + (18446744073709551424#64 + BitVec.ofNat 64 (8 * i)) -
      (r 2 + (18446744073709551424#64 + BitVec.ofNat 64 (8 * lo))) =
        BitVec.ofNat 64 (8 * (i - lo)) := by
    clear * - left high
    bv_omega
  rv_run code' 344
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
    rv_run code' 344 348
    rv_run code' 348
    simp only [down] at host code ⊢
    refine (next _ _ ?_ ?_ ?_ ?_ more).1
    · clear next stored
      constructor <;> rv_fact
    · simpa only [subLiteral] using stored
    all_goals rv_fact
  · have target : 8#64 - BitVec.ofNat 64 (8 * (i - lo)) +
        (r 2 + (18446744073709551424#64 + BitVec.ofNat 64 (8 * i))) =
          r 2 + (18446744073709551424#64 + BitVec.ofNat 64 (8 * (lo + 1))) := by
      clear * - left high
      bv_omega
    rv_run code' 344
    rw [target]
    clear size target
    have keep := host.keep
    simp only [subLiteral] at times
    have one := (BitVec.add_assoc (r 2) 18446744073709551424#64
      (BitVec.ofNat 64 (8 * (lo + 1)))).symm
    have two := (BitVec.add_assoc (r 2) 18446744073709551424#64 (BitVec.ofNat 64 (8 * lo))).symm
    rv_call leads_moveTimes (b := r 2 + 18446744073709551424#64) (lo := lo) (i := i) (w := w) moves
      with q heap' changes' opened
    have stored := Times.fill (v := w i) (by decide) low opened
    have code' := code .sequenceLocks
    clear times opened one two
    rv_run code' 348
    refine (next _ _ ?_ ?_ ?_ ?_ more).1
    · clear next stored
      constructor <;> rv_fact
    · simpa only [subLiteral, BitVec.add_assoc] using stored
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The rounds of the insertion sort. -/
theorem rounds (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688))
    (moves : lib.Covers (moveLibrary p)) (left : lo < i) (high : i < 11) :
    More p lib cell r m b n g l a xs lo i := by
  obtain ⟨k, count⟩ : ∃ k, i + k = 11 := ⟨11 - i, by omega⟩
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    intro w u heap frame round u9 u24
    have more : i + 1 < 11 → More p lib cell r m b n g l a xs lo (i + 1) := fun lt =>
      ih (by omega) lt (by omega)
    have lower := fun u frame => @lower p lib cell m r b n g l a w lo i xs u heap link stack moves
        frame left
      high round
    have upper := fun u frame => @upper p lib cell m r b n g l a w lo i xs u heap link stack frame
        left
      high round
    have one := round.times i (by omega) high
    have two := round.times lo (le_refl _) (by omega)
    have small := round.small
    have low := small lo
    have value := small i
    obtain ⟨host, code, u2, u8, u18, u19, u20, u21, u22, u25, kept, s1, s8, s9, s18, s19, s20,
      s21, s22, s23, s24, s25, s26, sg, changes, links, level, height, fits⟩ := frame
    have code' := code .sequenceLocks
    have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
    have ⟨blockShown, blockFixed⟩ := links
    have up : BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := step_up 8 i
    rv_run code' 320 366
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

end BtcLean.Impl.ISA.RV64.Chain.LockSort
