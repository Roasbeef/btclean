import BtcLean.Impl.ISA.RV64.Chain.Stamp
import BtcLean.Impl.ISA.X86.Chain.MedianSort
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.SortTimes

/-!
  # The median time past in Core on x86-64

  `CBlockIndex::GetMedianTimePast` copies the times of an entry and of up to
  ten entries below it to the stack, sorts them and returns the one in the
  middle. `MedianSort` has the rounds of the inlined sort.

  Checked claims:
  * `leads_medianTimePast`: the function returns `medianTimePast` of the
    headers of the branch.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus (median medianTimePast)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt EntryAt Times Round slots stamp slots_stamp
  eighth)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide MedianSort

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {es : Branch} {lo : Nat} {xs : List Nat}

/-- The frame while the function collects the times from the index `lo`. -/
private structure Gathering (p : Permissions) (fs : Word) (r : Nat → Word)
    (m : Memory) (es : Branch) (lo : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  code : Linked p CoreHeaderAMD64.image heap
  sorts : Linked p CoreConnectAMD64.image heap
  u4 : u 4 = r 4 - 152#64
  u3 : u 3 = r 4 - 152#64 + BitVec.ofNat 64 (8 * lo)
  u13 : u 13 = r 4 - 64#64
  df : Forward u
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  sg : readLE heap (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 4 - 4264#64, 4264)] m heap
  times : Times heap (r 4 - 152#64) (stamp es) lo 11

/-- What follows the last time. -/
private abbrev Rest (p : Permissions) (lib : Library) (fs : Word) (r : Nat → Word) (m : Memory)
    (es : Branch) (lo : Nat) (post : State → Prop) : Prop :=
  ∀ u g heap, Gathering p fs r m es lo u heap →
    u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (lo + 1)) →
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 81#64, u, g, heap, fs⟩ post

set_option maxRecDepth 65536 in
/-- The function stores the time for the index `j`. -/
private theorem step {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (host : Host p lib fs) (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (value : stamp es j = e.2.time.toNat) (few : j < 11) {u : Nat → Word} {g : Flags}
    {heap : Memory} (frame : Gathering p fs r m es (j + 1) u heap)
    (chain : EntryAt (user p) e.1 e.2 rest m)
    (u7 : u 7 = e.1) (u0 : u 0 = BitVec.ofNat 64 (10 - j))
    (full : j = 0 → ∀ u g heap, Gathering p fs r m es j u heap →
      u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (j + 1)) →
      Leads p lib ⟨coreAMD64GetMedianTimePastBase + 81#64, u, g, heap, fs⟩ post)
    (more : 0 < j → ∀ u g heap, Gathering p fs r m es j u heap →
      u 12 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (j + 1)) → u 7 = rest.tip →
      u 0 = BitVec.ofNat 64 (11 - j) →
      Leads p lib ⟨coreAMD64GetMedianTimePastBase + 76#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 48#64, u, g, heap, fs⟩ post := by
  obtain ⟨code, sorts, u4, u3, u13, df, s15, s14, s13, s12, s5, s3, sg, changes, times⟩ := frame
  have code' := code .getMedianTimePast
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨shown, fixed⟩ := chain.links.user
  obtain ⟨shown', fixed'⟩ := chain.fields.user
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
  have count : (BitVec.ofNat 64 (10 - j)).setWidth 32 + 1#32 = BitVec.ofNat 32 (11 - j) := by
    clear * - few
    bv_omega
  x_run code' 76 81
  simp only [down, word, count, wide_small (show 11 - j < 2 ^ 32 by omega),
    toInt_small32 (show 11 - j < 2 ^ 31 by omega)] at code sorts ⊢
  refine leads_branch (fun all => ?_) fun some => ?_
  · refine full (by clear * - all few; omega) _ _ _ ?_ ?_
    · clear all full more value
      constructor
      case times => simpa only [subLiteral] using stored
      all_goals clear stored; x_fact
    · x_fact
  · refine more (by clear * - some few; omega) _ _ _ ?_ ?_ ?_ ?_
    · clear some full more value
      constructor
      case times => simpa only [subLiteral] using stored
      all_goals clear stored; x_fact
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- The function collects the time for the index `j` and those below it. -/
private theorem gather {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (host : Host p lib fs) (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (at_ : es.drop (10 - j) = e :: rest) (few : j < 11)
    (next : Rest p lib fs r m es (11 - min 11 es.length) post) {u : Nat → Word} {g : Flags}
    {heap : Memory} (frame : Gathering p fs r m es (j + 1) u heap)
    (chain : BranchAt (user p) (e :: rest) m) (u7 : u 7 = e.1)
    (u0 : u 0 = BitVec.ofNat 64 (10 - j)) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase + 48#64, u, g, heap, fs⟩ post := by
  induction j using Nat.strong_induction_on generalizing e rest u g heap with | h j ih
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
  refine step host stack value few frame chain.1 u7 u0 (fun zero u g heap frame u12 => ?_)
    fun pos u g heap frame u12 u7 u0 => ?_
  · subst zero
    rw [show min 11 es.length = 11 by omega] at next
    exact next _ _ _ frame u12
  · have code' := frame.code .getMedianTimePast
    x_run code' 48 81
    cases rest with
    | nil =>
      rw [List.length_nil] at size
      rw [show 11 - min 11 es.length = j by omega] at next
      rw [Branch.tip, ite_eq_left rfl]
      exact next _ _ _ frame u12
    | cons f rest =>
      have live := host.live (a := f.1) (by have := chain.2.1.links.user.1; region)
      rw [Branch.tip, ite_eq_right live]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      refine ih i (Nat.lt_succ_self i) ?_ (by omega) frame chain.2 u7
        (u0.trans (congrArg _ (by omega)))
      rw [show 10 - i = 10 - (i + 1) + 1 by omega, ← List.drop_drop, at_]
      rfl

set_option maxRecDepth 65536 in
/-- The function sorts the collected times. -/
private theorem sorting (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (few : lo < 11)
    (perm : (slots (stamp es) lo 11).Perm xs) :
    Rest p lib fs r m es lo (Told r f m fs (median xs)) := by
  intro u g heap frame u12
  have small : ∀ j, stamp es j < 2 ^ 32 := by
    intro j
    rw [stamp]
    cases es.headers[10 - j]? with
    | none => decide
    | some x => exact x.time.toNat_lt
  obtain ⟨code, sorts, u4, u3, u13, df, s15, s14, s13, s12, s5, s3, sg, changes, times⟩ := frame
  have code' := code .getMedianTimePast
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have start := times
  have size : r 4 + 18446744073709551552#64 -
      (r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * lo))) =
        BitVec.ofNat 64 (8 * (11 - lo)) := by
    clear * - few
    bv_omega
  have amount := eighth (n := 11 - lo) (by omega)
  have apart : r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * lo)) ≠
      r 4 + 18446744073709551552#64 := by
    clear * - few
    bv_omega
  x_run code' 320
  simp only [size, amount] at code sorts ⊢
  refine leads_branch (fun none => absurd none apart) fun _ => ?_
  have code' := code .getMedianTimePast
  x_run code' 320
  have fits : (r 4 + 18446744073709551552#64 -
      (r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * lo)))).toInt ≤ (128#64).toInt := by
    rw [size, toInt_small (by omega), toInt_small (by omega)]
    omega
  x_call leads_sortMedianTimes host sorts with q heap' changes' _
  clear fits size amount apart
  have times := (times.keep (rs := [(r 4 - 160#64, 8)]) (by region) fun j le lt => clear_cons (by
    clear * - lt
    region) clear_nil).keep changes' fun j le lt => clear_cons (by
    clear * - lt
    region) clear_nil
  have code' := code .getMedianTimePast
  x_run code' 320
  refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
  swap
  · rw [toInt_small (by omega)]
    omega
  by_cases one : lo = 10
  · subst one
    x_run code' 320
    refine finish host link stack top ?_ few times (fun j le lt => by omega) perm
    clear times
    constructor <;> x_fact
  · have other : r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * (lo + 1))) ≠
        r 4 + 18446744073709551552#64 := by
      clear * - few one
      bv_omega
    have round : Round (r 4 - 152#64) xs lo (lo + 1) (stamp es) heap' :=
      ⟨times, fun j le lt => by omega, perm, small⟩
    clear times small perm start
    x_run code' 320 429
    refine leads_branch (fun none => absurd none other) fun _ => ?_
    x_run code' 429
    refine rounds host link stack top (Nat.lt_succ_self lo) (by omega) _ _ _ _ ?_ round ?_ ?_
    · clear round
      constructor <;> x_fact
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- `GetMedianTimePast` of the tip at RDI returns the median of the times of
the last eleven headers. -/
theorem leads_medianTimePast (host : Host p lib fs) (code : Linked p CoreHeaderAMD64.image m)
    (sorts : Linked p CoreConnectAMD64.image m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4264#64, 4264))
    (top : Shown (reads p) 8 (r 4, 8)) (chain : BranchAt (user p) es m) (tip : r 7 = es.tip)
    (some : es ≠ []) :
    Leads p lib ⟨coreAMD64GetMedianTimePastBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64GetMedianTimePastBase, r, f, m, fs⟩ [(r 4 - 4264#64, 4264)]
        fun q _ => q 0 = BitVec.ofNat 64 (medianTimePast es.headers)) := by
  cases es with
  | nil => exact absurd rfl some
  | cons e rest =>
    have ⟨guard, guardFixed, keep, _, _⟩ := host
    have code' := code .getMedianTimePast
    rw [Branch.tip] at tip
    have chain' := fun _ : Unit => chain
    x_run code' 48
    refine gather (j := 10) (es := e :: rest) host stack rfl (by decide) ?_ ?_ (chain' ()) ?_ ?_
    · exact sorting host link stack top (by rw [List.length_cons]; omega) (slots_stamp _ rfl)
    · constructor
      case times => intro j le lt; omega
      case u3 =>
        simp only [↓readPut, subLiteral, BitVec.add_assoc]
        exact congrArg (r 4 + ·) (by decide)
      all_goals x_fact
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
