import BtcLean.Impl.ISA.RV64.Chain.LockSort
import BtcLean.Impl.ISA.RV64.Chain.MedianTimePast

/-!
  # The parent's median time past in Core's sequence locks on RV64

  `SequenceLocks` contains an inlined copy of `CBlockIndex::GetMedianTimePast`.
  It copies the times of the parent and of up to ten entries below it to the
  stack and sorts them. `LockSort` has the rounds of the sort and the result.

  Checked claims:
  * `gather`: the function collects the times of the last eleven headers.
  * `sorting`: from the collected times the function returns the result for
    their median.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.LockTimes

open BtcLean.Consensus (median)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide LockSort

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {b : Word} {n g : Nat} {l : Int × Int} {a : Word} {es : Branch} {lo : Nat} {xs : List Nat}

/-- The frame while the function collects the times from the index `lo`. -/
structure Gathering (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (b : Word) (n g : Nat) (l : Int × Int) (a : Word) (es : Branch) (lo : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreConnectRV64.image heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 208#64
  /-- The place of the last time. -/
  u8 : u 8 = r 2 - 192#64 + BitVec.ofNat 64 (8 * lo)
  /-- The lock by height. -/
  u18 : u 18 = BitVec.ofInt 64 l.1
  /-- The block. -/
  u19 : u 19 = a
  /-- The lock by time. -/
  u20 : u 20 = BitVec.ofInt 64 l.2
  /-- The address of the guard. -/
  u21 : u 21 = cell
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
  /-- The times. -/
  times : Times heap (r 2 - 192#64) (stamp es) lo 11

/-- What follows the last time. -/
abbrev Rest (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (b : Word) (n g : Nat) (l : Int × Int) (a : Word) (es : Branch) (lo : Nat)
    (post : State → Prop) : Prop :=
  ∀ u heap, Gathering p lib cell r m b n g l a es lo u heap →
    u 9 = r 2 - 192#64 + BitVec.ofNat 64 (8 * (lo + 1)) → u 22 = BitVec.ofNat 64 (11 - lo) →
    u 23 = BitVec.ofNat 64 (8 * (11 - lo)) →
    Leads p lib ⟨coreRV64SequenceLocksBase + 104#64, u, heap⟩ post

set_option maxRecDepth 65536 in
/-- The function stores the time for the index `j`. -/
private theorem step {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688))
    (own : Owned p.readable p.writable 4 (b, 4 * n))
    (value : stamp es j = e.2.time.toNat) (few : j < 11) {u : Nat → Word} {heap : Memory}
    (frame : Gathering p lib cell r m b n g l a es (j + 1) u heap)
    (chain : EntryAt p e.1 e.2 rest m)
    (u15 : u 15 = e.1) (u13 : u 13 = r 2 - 192#64)
    (full : j = 0 → ∀ u heap, Gathering p lib cell r m b n g l a es j u heap →
      u 9 = r 2 - 192#64 + BitVec.ofNat 64 (8 * (j + 1)) →
      Leads p lib ⟨coreRV64SequenceLocksBase + 96#64, u, heap⟩ post)
    (more : 0 < j → ∀ u heap, Gathering p lib cell r m b n g l a es j u heap →
      u 9 = r 2 - 192#64 + BitVec.ofNat 64 (8 * (j + 1)) → u 15 = rest.tip →
      u 13 = r 2 - 192#64 →
      Leads p lib ⟨coreRV64SequenceLocksBase + 76#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64SequenceLocksBase + 80#64, u, heap⟩ post := by
  obtain ⟨host, code, u2, u8, u18, u19, u20, u21, u25, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, sg, changes, links, level, height, fits, times⟩ := frame
  have code' := code .sequenceLocks
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have ⟨blockShown, blockFixed⟩ := links
  obtain ⟨shown, fixed⟩ := chain.links
  obtain ⟨shown', fixed'⟩ := chain.fields
  have time := chain.time
  have previous := chain.previous
  have down : BitVec.ofNat 64 (8 * (j + 1)) + 18446744073709551608#64 =
      BitVec.ofNat 64 (8 * j) := by
    clear * - few
    bv_omega
  have word : e.2.time.toBitVec.setWidth 64 = BitVec.ofNat 64 (stamp es j) := by
    rw [value]
    exact (BitVec.ofNat_toNat 64 e.2.time.toBitVec).symm
  have stored := times.push (by decide) few
  simp only [subLiteral, BitVec.add_assoc] at stored
  clear times
  rv_run code' 76 96
  simp only [down, word] at host code ⊢
  refine leads_branch (fun start => ?_) fun other => ?_
  · refine full (by clear * - start few; bv_omega) _ _ ?_ ?_
    · clear start full more value own
      constructor
      case times => simpa only [subLiteral] using stored
      all_goals clear stored; rv_fact
    · rv_fact
  · refine more (Nat.pos_of_ne_zero ?_) _ _ ?_ ?_ ?_ ?_
    · rintro rfl
      exact other (by simp)
    · clear other full more value own
      constructor
      case times => simpa only [subLiteral] using stored
      all_goals clear stored; rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The number of times is known. There are two copies of this code. -/
private theorem counted {post : State → Prop} {j : Nat} (few : j < 11)
    (next : Rest p lib cell r m b n g l a es j post) {u : Nat → Word} {heap : Memory}
    (frame : Gathering p lib cell r m b n g l a es j u heap)
    (u9 : u 9 = r 2 - 192#64 + BitVec.ofNat 64 (8 * (j + 1))) :
    Leads p lib ⟨coreRV64SequenceLocksBase + 96#64, u, heap⟩ post ∧
      Leads p lib ⟨coreRV64SequenceLocksBase + 438#64, u, heap⟩ post := by
  obtain ⟨host, code, u2, u8, u18, u19, u20, u21, u25, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, sg, changes, links, level, height, fits, times⟩ := frame
  have code' := code .sequenceLocks
  have size : r 2 + 18446744073709551512#64 -
      (r 2 + (18446744073709551424#64 + BitVec.ofNat 64 (8 * j))) =
        BitVec.ofNat 64 (8 * (11 - j)) := by
    clear * - few
    bv_omega
  have amount := eighth (n := 11 - j) (by omega)
  constructor
  · rv_run code' 104
    simp only [size, amount]
    refine next _ _ ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact
  · rv_run code' 104
    simp only [size, amount]
    refine leads_branch (fun none => ?_) fun _ => ?_
    · exact absurd none (by clear * - few; bv_omega)
    rv_run code' 104
    refine next _ _ ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function collects the time for the index `j` and those below it. -/
theorem gather {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688))
    (own : Owned p.readable p.writable 4 (b, 4 * n))
    (at_ : es.drop (10 - j) = e :: rest) (few : j < 11)
    (next : Rest p lib cell r m b n g l a es (11 - min 11 es.length) post) {u : Nat → Word}
    {heap : Memory} (frame : Gathering p lib cell r m b n g l a es (j + 1) u heap)
    (chain : BranchAt p (e :: rest) m) (u15 : u 15 = e.1) (u13 : u 13 = r 2 - 192#64) :
    Leads p lib ⟨coreRV64SequenceLocksBase + 80#64, u, heap⟩ post := by
  induction j using Nat.strong_induction_on generalizing e rest u heap with | h j ih
  have size : es.length = 10 - j + 1 + rest.length := by
    have := congrArg List.length at_
    rw [List.length_drop, List.length_cons] at this
    omega
  have value : stamp es j = e.2.time.toNat := by
    have : es[10 - j]? = some e := by
      rw [← List.head?_drop, at_]
      rfl
    rw [stamp, Branch.headers, List.getElem?_map, this]
    rfl
  refine step stack own value few frame chain.1 u15 u13 (fun zero u heap frame u9 => ?_)
    fun pos u heap frame u9 u15 u13 => ?_
  · subst zero
    rw [show min 11 es.length = 11 by omega] at next
    exact (counted few next frame u9).1
  · have host := frame.host
    have code' := frame.code .sequenceLocks
    rv_run code' 80 438
    cases rest with
    | nil =>
      rw [List.length_nil] at size
      rw [show 11 - min 11 es.length = j by omega] at next
      rw [Branch.tip, ite_eq_left rfl]
      exact (counted few next frame u9).2
    | cons f rest =>
      have live := host.live (a := f.1) (by have := chain.2.1.links.shown; region)
      rw [Branch.tip, ite_eq_right live]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      refine ih i (Nat.lt_succ_self i) ?_ (by omega) frame chain.2 u15 u13
      rw [show 10 - i = 10 - (i + 1) + 1 by omega, ← List.drop_drop, at_]
      rfl

set_option maxRecDepth 65536 in
/-- The function sorts the collected times. -/
theorem sorting (moves : lib.Covers (moveLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4688#64, 4688)) (few : lo < 11)
    (perm : (slots (stamp es) lo 11).Perm xs) :
    Rest p lib cell r m b n g l a es lo (Told r m b n g l (median xs)) := by
  intro u heap frame u9 u22 u23
  have small : ∀ j, stamp es j < 2 ^ 32 := by
    intro j
    rw [stamp]
    cases es.headers[10 - j]? with
    | none => decide
    | some x => exact x.time.toNat_lt
  obtain ⟨host, code, u2, u8, u18, u19, u20, u21, u25, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, sg, changes, links, level, height, fits, times⟩ := frame
  have code' := code .sequenceLocks
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have ⟨blockShown, blockFixed⟩ := links
  have keep := host.keep
  have start := times
  have some : BitVec.ofNat 64 (11 - lo) ≠ 0#64 := by
    clear * - few
    bv_omega
  rv_run code'
  rv_call leads_leadingZeros moves with q heap' changes' zeros
  have times := times.keep changes' fun j le lt => clear_cons (by
    clear * - lt
    region) clear_nil
  clear zeros
  have fits : (r 2 + 18446744073709551512#64 -
      (r 2 + (18446744073709551424#64 + BitVec.ofNat 64 (8 * lo)))).toInt ≤ (128#64).toInt := by
    have size : r 2 + 18446744073709551512#64 -
        (r 2 + (18446744073709551424#64 + BitVec.ofNat 64 (8 * lo))) =
          BitVec.ofNat 64 (8 * (11 - lo)) := by
      clear * - few
      bv_omega
    rw [size, toInt_small (by omega), toInt_small (by omega)]
    omega
  have code' := code .sequenceLocks
  rv_run code'
  rv_call leads_sortTimes host code with q' heap'' changes'' _
  clear fits
  have times := times.keep changes'' fun j le lt => clear_cons (by
    clear * - lt
    region) clear_nil
  have code' := code .sequenceLocks
  rv_run code' 232
  refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
  swap
  · rw [toInt_small (by omega)]
    omega
  by_cases one : lo = 10
  · subst one
    rv_run code' 232
    refine finish (cell := cell) (a := a) link stack ?_ few times
      (fun j le lt => by omega) perm small
    clear times
    constructor <;> rv_fact
  · have other : r 2 + (18446744073709551424#64 + BitVec.ofNat 64 (8 * (lo + 1))) ≠
        r 2 + 18446744073709551512#64 := by
      clear * - few one
      bv_omega
    have two := start (lo + 1) (by omega) (by omega)
    have zero := start lo (le_refl _) few
    have round : Round (r 2 - 192#64) xs lo (lo + 1) (stamp es) heap'' :=
      ⟨times, fun j le lt => by omega, perm, small⟩
    have first := small lo
    have second := small (lo + 1)
    have up : BitVec.ofNat 64 (8 * (lo + 1)) + 8#64 = BitVec.ofNat 64 (8 * (lo + 1 + 1)) :=
      step_up 8 (lo + 1)
    have more : lo + 1 + 1 < 11 → More p lib cell r m b n g l a xs lo (lo + 1 + 1) := fun lt =>
      rounds link stack moves (by omega) lt
    clear times small perm start
    rv_run code' 232
    rw [ite_eq_right other]
    rv_run code' 320 366
    simp only [up]
    refine leads_branch (fun more' => ?_) fun less => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at more'
      refine upper (i := lo + 1) link stack ?_ (Nat.lt_succ_self lo) (by omega) round (by omega)
        ?_ ?_ ?_ ?_ more
      · clear round one two zero up more
        constructor <;> rv_fact
      all_goals rv_fact
    · rw [toInt_small (by omega), toInt_small (by omega)] at less
      refine lower (i := lo + 1) link stack moves ?_ (Nat.lt_succ_self lo) (by omega) round
        (by omega) ?_ ?_ ?_ ?_ ?_ more
      · clear round one two zero up more
        constructor <;> rv_fact
      all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.LockTimes
