import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.SortTimes
import BtcLean.Impl.ISA.RV64.Chain.MedianSort

/-!
  # The median time past in Core on RV64

  `CBlockIndex::GetMedianTimePast` copies the times of an entry and of up to
  ten entries below it to the stack, sorts them and returns the one in the
  middle. `MedianSort` has the rounds of the inlined sort.

  Checked claims:
  * `leads_medianTimePast`: the function returns `medianTimePast` of the
    headers of the branch.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (median medianTimePast medianTimeSpan)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide MedianSort

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {es : Branch} {lo : Nat} {xs : List Nat}

/-- The time that the function stores at the index `j`. The tip is the last. -/
def stamp (es : Branch) (j : Nat) : Nat :=
  ((es.headers[10 - j]?).map fun x => x.time.toNat).getD 0

/-- The frame while the function collects the times from the index `lo`. -/
private structure Gathering (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (es : Branch) (lo : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  host : Host p lib cell heap
  code : Linked p CoreHeaderRV64.image heap
  sorts : Linked p CoreConnectRV64.image heap
  u2 : u 2 = r 2 - 176#64
  u8 : u 8 = r 2 - 176#64 + BitVec.ofNat 64 (8 * lo)
  u18 : u 18 = cell
  u22 : u 22 = r 2 - 88#64
  kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  sg : readLE heap (r 2 - 88#64) 8 = readLE heap cell 8
  changes : Changes [(r 2 - 4272#64, 4272)] m heap
  times : Times heap (r 2 - 176#64) (stamp es) lo 11

/-- What follows the last time. -/
private abbrev Rest (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (es : Branch) (lo : Nat) (post : State → Prop) : Prop :=
  ∀ u heap, Gathering p lib cell r m es lo u heap →
    u 9 = r 2 - 176#64 + BitVec.ofNat 64 (8 * (lo + 1)) → u 19 = BitVec.ofNat 64 (11 - lo) →
    u 20 = BitVec.ofNat 64 (8 * (11 - lo)) →
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 74#64, u, heap⟩ post

/-- The number of times as a shift of the size. -/
theorem eighth {n : Nat} (small : n < 2 ^ 32) :
    (BitVec.ofNat 64 (8 * n)).sshiftRight 3 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_small (by omega), toInt_small (by omega),
    Int.shiftRight_eq_div_pow]
  omega

set_option maxRecDepth 65536 in
/-- The function stores the time for the index `j`. -/
private theorem step {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (value : stamp es j = e.2.time.toNat) (few : j < 11) {u : Nat → Word} {heap : Memory}
    (frame : Gathering p lib cell r m es (j + 1) u heap) (chain : EntryAt p e.1 e.2 rest m)
    (u10 : u 10 = e.1) (u14 : u 14 = r 2 - 176#64)
    (full : j = 0 → ∀ u heap, Gathering p lib cell r m es j u heap →
      u 9 = r 2 - 176#64 + BitVec.ofNat 64 (8 * (j + 1)) →
      Leads p lib ⟨coreRV64GetMedianTimePastBase + 66#64, u, heap⟩ post)
    (more : 0 < j → ∀ u heap, Gathering p lib cell r m es j u heap →
      u 9 = r 2 - 176#64 + BitVec.ofNat 64 (8 * (j + 1)) → u 10 = rest.tip →
      u 14 = r 2 - 176#64 →
      Leads p lib ⟨coreRV64GetMedianTimePastBase + 46#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 50#64, u, heap⟩ post := by
  obtain ⟨host, code, sorts, u2, u8, u18, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg,
    changes, times⟩ := frame
  have code' := code .getMedianTimePast
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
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
  rv_run code' 46 66
  simp only [down, word] at host code sorts ⊢
  refine leads_branch (fun start => ?_) fun other => ?_
  · refine full (by clear * - start few; bv_omega) _ _ ?_ ?_
    · clear start full more value
      constructor
      case times => simpa only [subLiteral] using stored
      all_goals clear stored; rv_fact
    · rv_fact
  · refine more (Nat.pos_of_ne_zero ?_) _ _ ?_ ?_ ?_ ?_
    · rintro rfl
      exact other (by simp)
    · clear other full more value
      constructor
      case times => simpa only [subLiteral] using stored
      all_goals clear stored; rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The number of times is known. There are two copies of this code. -/
private theorem counted {post : State → Prop} {j : Nat} (few : j < 11)
    (next : Rest p lib cell r m es j post) {u : Nat → Word} {heap : Memory}
    (frame : Gathering p lib cell r m es j u heap)
    (u9 : u 9 = r 2 - 176#64 + BitVec.ofNat 64 (8 * (j + 1))) :
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 66#64, u, heap⟩ post ∧
      Leads p lib ⟨coreRV64GetMedianTimePastBase + 388#64, u, heap⟩ post := by
  obtain ⟨host, code, sorts, u2, u8, u18, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg,
    changes, times⟩ := frame
  have code' := code .getMedianTimePast
  have size : r 2 + 18446744073709551528#64 -
      (r 2 + (18446744073709551440#64 + BitVec.ofNat 64 (8 * j))) =
        BitVec.ofNat 64 (8 * (11 - j)) := by
    clear * - few
    bv_omega
  have amount := eighth (n := 11 - j) (by omega)
  constructor
  · rv_run code' 74
    simp only [size, amount]
    refine next _ _ ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact
  · rv_run code' 74
    simp only [size, amount]
    refine leads_branch (fun none => ?_) fun _ => ?_
    · exact absurd none (by clear * - few; bv_omega)
    rv_run code' 74
    refine next _ _ ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function collects the time for the index `j` and those below it. -/
private theorem gather {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (at_ : es.drop (10 - j) = e :: rest) (few : j < 11)
    (next : Rest p lib cell r m es (11 - min 11 es.length) post) {u : Nat → Word}
    {heap : Memory} (frame : Gathering p lib cell r m es (j + 1) u heap)
    (chain : BranchAt p (e :: rest) m) (u10 : u 10 = e.1) (u14 : u 14 = r 2 - 176#64) :
    Leads p lib ⟨coreRV64GetMedianTimePastBase + 50#64, u, heap⟩ post := by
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
  refine step stack value few frame chain.1 u10 u14 (fun zero u heap frame u9 => ?_)
    fun pos u heap frame u9 u10 u14 => ?_
  · subst zero
    rw [show min 11 es.length = 11 by omega] at next
    exact (counted few next frame u9).1
  · have host := frame.host
    have code' := frame.code .getMedianTimePast
    rv_run code' 50 388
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
      refine ih i (Nat.lt_succ_self i) ?_ (by omega) frame chain.2 u10 u14
      rw [show 10 - i = 10 - (i + 1) + 1 by omega, ← List.drop_drop, at_]
      rfl

set_option maxRecDepth 65536 in
/-- The function sorts the collected times. -/
private theorem sorting (moves : lib.Covers (moveLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272)) (few : lo < 11)
    (perm : (slots (stamp es) lo 11).Perm xs) :
    Rest p lib cell r m es lo (Told r m (median xs)) := by
  intro u heap frame u9 u19 u20
  have small : ∀ j, stamp es j < 2 ^ 32 := by
    intro j
    rw [stamp]
    cases es.headers[10 - j]? with
    | none => decide
    | some x => exact x.time.toNat_lt
  obtain ⟨host, code, sorts, u2, u8, u18, u22, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg,
    changes, times⟩ := frame
  have code' := code .getMedianTimePast
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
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
  have fits : (r 2 + 18446744073709551528#64 -
      (r 2 + (18446744073709551440#64 + BitVec.ofNat 64 (8 * lo)))).toInt ≤ (128#64).toInt := by
    have size : r 2 + 18446744073709551528#64 -
        (r 2 + (18446744073709551440#64 + BitVec.ofNat 64 (8 * lo))) =
          BitVec.ofNat 64 (8 * (11 - lo)) := by
      clear * - few
      bv_omega
    rw [size, toInt_small (by omega), toInt_small (by omega)]
    omega
  have code' := code .getMedianTimePast
  rv_run code'
  rv_call leads_sortMedianTimes host sorts with q' heap'' changes'' _
  clear fits
  have times := times.keep changes'' fun j le lt => clear_cons (by
    clear * - lt
    region) clear_nil
  have code' := code .getMedianTimePast
  rv_run code' 202
  refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
  swap
  · rw [toInt_small (by omega)]
    omega
  by_cases one : lo = 10
  · subst one
    rv_run code' 202
    refine finish (cell := cell) link stack ?_ few times (fun j le lt => by omega) perm
    clear times
    constructor <;> rv_fact
  · have other : r 2 + (18446744073709551440#64 + BitVec.ofNat 64 (8 * (lo + 1))) ≠
        r 2 + 18446744073709551528#64 := by
      clear * - few one
      bv_omega
    have two := start (lo + 1) (by omega) (by omega)
    have zero := start lo (le_refl _) few
    have round : Round (r 2 - 176#64) xs lo (lo + 1) (stamp es) heap'' :=
      ⟨times, fun j le lt => by omega, perm, small⟩
    have first := small lo
    have second := small (lo + 1)
    have up : BitVec.ofNat 64 (8 * (lo + 1)) + 8#64 = BitVec.ofNat 64 (8 * (lo + 1 + 1)) :=
      step_up 8 (lo + 1)
    have more : lo + 1 + 1 < 11 → More p lib cell r m xs lo (lo + 1 + 1) := fun lt =>
      rounds link stack moves (by omega) lt
    clear times small perm start
    rv_run code' 202
    rw [ite_eq_right other]
    rv_run code' 270 316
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

set_option maxRecDepth 65536 in
/-- `GetMedianTimePast` of the tip at A0 returns the median of the times of
the last eleven headers. -/
theorem leads_medianTimePast (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (sorts : Linked p CoreConnectRV64.image m) (moves : lib.Covers (moveLibrary p))
    (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272)) (chain : BranchAt p es m)
    (tip : r 10 = es.tip) (some : es ≠ []) :
    Leads p lib ⟨coreRV64GetMedianTimePastBase, r, m⟩
      (Returned ⟨coreRV64GetMedianTimePastBase, r, m⟩ [(r 2 - 4272#64, 4272)] fun q _ =>
        q 10 = BitVec.ofNat 64 (medianTimePast es.headers)) := by
  cases es with
  | nil => exact absurd rfl some
  | cons e rest =>
    have host' := host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
    have code' := code .getMedianTimePast
    rw [Branch.tip] at tip
    have chain' := fun _ : Unit => chain
    rv_run code' 50
    refine gather (cell := cell) (j := 10) (es := e :: rest) stack rfl (by decide) ?_ ?_
      (chain' ()) ?_ ?_
    · exact sorting moves link stack (by rw [List.length_cons]; omega) (slots_stamp _ rfl)
    · constructor
      case times => intro j le lt; omega
      case u8 =>
        simp only [↓readPut, subLiteral, BitVec.add_assoc]
        exact congrArg (r 2 + ·) (by decide)
      all_goals rv_fact
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
