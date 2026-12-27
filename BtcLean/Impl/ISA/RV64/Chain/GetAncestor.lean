import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64

/-!
  # The search for an ancestor in Core on RV64

  Checked claims:
  * `leads_getAncestor`: the function returns the entry of the branch at the
    wanted height.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word}
  {es : Branch} {h : Nat}

/-- The function has returned the ancestor. -/
private abbrev Found (r : Nat → Word) (m : Memory) (a : Word) : State → Prop :=
  Returned ⟨coreRV64GetAncestorBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ => q 10 = a

/-- The frame during the walk. -/
private structure Walk (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (e : Word × BlockHeader) (rest : Branch) (h : Nat) (u : Nat → Word)
    (heap : Memory) : Prop where
  host : Host p lib cell heap
  code : Linked p CoreHeaderRV64.image heap
  chain : BranchAt p (e :: rest) heap
  u2 : u 2 = r 2 - 32#64
  u6 : u 6 = cell
  u11 : u 11 = BitVec.ofNat 64 h
  u16 : u 16 = e.1
  u17 : u 17 = 1#64
  kept : Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  sg : readLE heap (r 2 - 24#64) 8 = readLE heap cell 8
  changes : Changes [(r 2 - 32#64, 32)] m heap

private theorem and_small {a b : Nat} (one : a < 2 ^ 31) (two : b < 2 ^ 31) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 b = BitVec.ofNat 64 (a &&& b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_small (by omega), toNat_small (by omega),
    toNat_small (lt_of_le_of_lt Nat.and_le_left (by omega))]

/-- Counting down in 32 bits. The code adds the negative number `c`. -/
theorem less {a : Nat} (b c : Nat) (sum : b + c = 2 ^ 64) (le : b ≤ a)
    (small : a < 2 ^ 31) :
    ((BitVec.ofNat 64 a + BitVec.ofNat 64 c).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 (a - b) := by
  have : BitVec.ofNat 64 a + BitVec.ofNat 64 c = BitVec.ofNat 64 (a - b) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [this, narrow_ofNat, signed_small (by omega)]

/-- The lowest bit tells whether a height is even. -/
theorem parity {a : Nat} (small : a < 2 ^ 31) :
    BitVec.ofNat 64 a &&& 1#64 = 0#64 ↔ a % 2 = 0 := by
  rw [show 1#64 = BitVec.ofNat 64 1 from rfl, and_small small (by decide),
    ofNat_same (lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide), Nat.and_one_is_mod]

private theorem clear {a : Nat} (small : a < 2 ^ 31) :
    BitVec.ofNat 64 a &&&
        ((BitVec.ofNat 64 a + 18446744073709551615#64).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 (lowClear a) := by
  cases a with
  | zero => decide
  | succ a =>
    rw [less 1 18446744073709551615 rfl (by omega) small, and_small small (by omega)]
    rfl

/-- The height behind the second pointer of an entry with an even height. -/
theorem even_skip {n : Nat} (even : n % 2 = 0) (some : 2 ≤ n) (small : n < 2 ^ 31) :
    BitVec.ofNat 64 (n - 1) &&& BitVec.ofNat 64 n = BitVec.ofNat 64 (skipHeight n) := by
  rw [skipHeight, ite_eq_right (by omega), ite_eq_right (by omega), lowClear, BitVec.and_comm,
    and_small small (by omega)]

/-- The height behind the second pointer of an entry with an odd height. -/
theorem odd_skip {n : Nat} (odd : n % 2 = 1) (some : 3 ≤ n) (small : n < 2 ^ 31) :
    ((((BitVec.ofNat 64 (n - 2) &&& BitVec.ofNat 64 (n - 1)) &&&
      (((BitVec.ofNat 64 (n - 2) &&& BitVec.ofNat 64 (n - 1)) +
        18446744073709551615#64).setWidth 32).signExtend 64) + 1#64).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 (skipHeight n) := by
  have first : lowClear (n - 1) ≤ n - 1 := Nat.and_le_left
  have second : lowClear (lowClear (n - 1)) ≤ lowClear (n - 1) := Nat.and_le_left
  rw [skipHeight, ite_eq_right (by omega), ite_eq_left odd, BitVec.and_comm,
    BitVec.and_comm (BitVec.ofNat 64 (n - 2)),
    and_small (by omega) (by omega), show (n - 1) &&& (n - 2) = lowClear (n - 1) from rfl,
    BitVec.and_comm, clear (by omega), show 1#64 = BitVec.ofNat 64 1 from rfl,
    count_up (by omega)]

/-- The code behind an entry whose second pointer is known. -/
private structure Onward (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (e : Word × BlockHeader) (rest : Branch) (h : Nat) (heap : Memory)
    (post : State → Prop) : Prop where
  jump : ∀ v, Walk p lib cell r m e rest h v heap →
    v 10 = (rest.below (skipHeight rest.length)).tip →
    v 13 = BitVec.ofNat 64 (skipHeight (rest.length - 1)) →
    v 14 = BitVec.ofNat 64 (skipHeight rest.length) →
    v 15 = BitVec.ofNat 64 (rest.length - 1) →
    Leads p lib ⟨coreRV64GetAncestorBase + 102#64, v, heap⟩ post
  step : ∀ v, Walk p lib cell r m e rest h v heap →
    v 15 = BitVec.ofNat 64 (rest.length - 1) →
    Leads p lib ⟨coreRV64GetAncestorBase + 156#64, v, heap⟩ post

section
variable {e : Word × BlockHeader} {rest : Branch} {u : Nat → Word} {heap : Memory}
  {post : State → Prop} (on : Onward p lib cell r m e rest h heap post)
  (walk : Walk p lib cell r m e rest h u heap)

include on walk

set_option maxRecDepth 65536 in
private theorem load (u13 : u 13 = BitVec.ofNat 64 (skipHeight (rest.length - 1)))
    (u14 : u 14 = BitVec.ofNat 64 (skipHeight rest.length))
    (u15 : u 15 = BitVec.ofNat 64 (rest.length - 1)) :
    Leads p lib ⟨coreRV64GetAncestorBase + 96#64, u, heap⟩ post := by
  obtain ⟨host, code, chain, u2, u6, u11, u16, u17, kept, s1, sg, changes⟩ := walk
  obtain ⟨shown, fixed⟩ := chain.1.links
  have skip := chain.1.skip
  have code' := code .getAncestor
  rv_run code' 102 156
  refine leads_branch (fun none => ?_) fun some => ?_
  · refine on.step _ ?_ ?_
    · constructor <;> rv_fact
    · rv_fact
  · refine on.jump _ ?_ ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    · rv_fact
      exact skip.resolve_left some
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The second pointer below the previous entry. -/
private theorem below (some : 3 ≤ rest.length)
    (u12 : u 12 = BitVec.ofNat 64 (rest.length - 1))
    (u14 : u 14 = BitVec.ofNat 64 (skipHeight rest.length))
    (u15 : u 15 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64GetAncestorBase + 72#64, u, heap⟩ post := by
  have walk' := walk
  obtain ⟨host, code, chain, u2, u6, u11, u16, u17, kept, s1, sg, changes⟩ := walk'
  have small := chain.1.small
  have two := less 2 18446744073709551614 rfl (by omega) small
  have three := less 3 18446744073709551613 rfl (by omega) small
  have code' := code .getAncestor
  rv_run code' 96
  refine leads_branch (fun even => ?_) fun odd => ?_
  · rv_run code' 96
    refine load on ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    · rv_fact
      rw [two, show rest.length - 2 = rest.length - 1 - 1 by omega]
      exact even_skip ((parity (by omega)).mp even) (by omega) (by omega)
    all_goals rv_fact
  · rv_run code' 96
    refine load on ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    · rv_fact
      have odd := mt (parity (by omega)).mpr odd
      rw [two, three, BitVec.and_comm (BitVec.ofNat 64 (rest.length - 2)),
        show rest.length - 3 = rest.length - 1 - 2 by omega,
        show rest.length - 2 = rest.length - 1 - 1 by omega]
      exact odd_skip (by omega) (by omega) (by omega)
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- An odd height of at least three. -/
private theorem odd (is : rest.length % 2 = 1) (some : 3 ≤ rest.length)
    (u12 : u 12 = BitVec.ofNat 64 (rest.length - 1))
    (u15 : u 15 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64GetAncestorBase + 52#64, u, heap⟩ post := by
  have walk' := walk
  obtain ⟨host, code, chain, u2, u6, u11, u16, u17, kept, s1, sg, changes⟩ := walk'
  have small := chain.1.small
  have two := less 2 18446744073709551614 rfl (by omega) small
  have code' := code .getAncestor
  rv_run code' 72
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · have := (ofNat_same (by omega) (by omega)).mp yes
    omega
  refine below on ?_ some ?_ ?_ ?_
  · constructor <;> rv_fact
  · rv_fact
  · rv_fact
    rw [two]
    exact odd_skip is some small
  · rv_fact

set_option maxRecDepth 65536 in
/-- An even height of at least two. -/
private theorem even (is : rest.length % 2 = 0) (some : 2 ≤ rest.length)
    (u12 : u 12 = BitVec.ofNat 64 (rest.length - 1))
    (u15 : u 15 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64GetAncestorBase + 136#64, u, heap⟩ post := by
  have walk' := walk
  obtain ⟨host, code, chain, u2, u6, u11, u16, u17, kept, s1, sg, changes⟩ := walk'
  have small := chain.1.small
  have code' := code .getAncestor
  have value := even_skip is some small
  have clip : ((BitVec.ofNat 64 (skipHeight rest.length)).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 (skipHeight rest.length) := by
    have := skipHeight_lt (h := rest.length) (by omega)
    rw [narrow_ofNat, signed_small (by omega)]
  obtain ⟨shown, fixed⟩ := chain.1.links
  have skip := chain.1.skip
  rv_run code' 72
  refine leads_branch (fun last => ?_) fun more => ?_
  · have two : rest.length = 2 := by
      have := (ofNat_same (by omega) (by omega)).mp last
      omega
    rv_run code' 102 156
    refine leads_branch (fun none => ?_) fun some => ?_
    · refine on.step _ ?_ ?_
      · constructor <;> rv_fact
      · rv_fact
        rw [two]
    · refine on.jump _ ?_ ?_ ?_ ?_ ?_
      · constructor <;> rv_fact
      · rv_fact
        exact skip.resolve_left some
      · rv_fact
        rw [two]
        rfl
      · rv_fact
        rw [value, clip]
      · rv_fact
        rw [two]
  · refine below on ?_ ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    · by_contra
      exact more (congrArg (BitVec.ofNat 64) (by omega : rest.length - 1 = 1))
    · rv_fact
    · rv_fact
      rw [value, clip]
    · rv_fact

set_option maxRecDepth 65536 in
/-- The start of a round. -/
private theorem front (some : 1 ≤ rest.length) (u15 : u 15 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreRV64GetAncestorBase + 38#64, u, heap⟩ post := by
  have walk' := walk
  obtain ⟨host, code, chain, u2, u6, u11, u16, u17, kept, s1, sg, changes⟩ := walk'
  have small := chain.1.small
  have one := less 1 18446744073709551615 rfl some small
  have code' := code .getAncestor
  rv_run code' 96
  refine leads_branch (fun last => ?_) fun more => ?_
  · have last : rest.length = 1 := (ofNat_same (by omega) (by decide)).mp last
    rv_run code' 96
    refine load on ?_ ?_ ?_ ?_
    · constructor <;> rv_fact
    · rv_fact
      rw [last]
      rfl
    · rv_fact
      rw [last]
      rfl
    · rv_fact
      rw [last]
  · have more : rest.length ≠ 1 := fun eq => more (congrArg (BitVec.ofNat 64) eq)
    rv_run code' 52 136
    refine leads_branch (fun is => ?_) fun is => ?_
    · refine even on ?_ ((parity small).mp is) (by omega) ?_ ?_
      · constructor <;> rv_fact
      · rv_fact
        exact one
      · rv_fact
    · refine odd on ?_ ?_ ?_ ?_ ?_
      · constructor <;> rv_fact
      · have := mt (parity small).mpr is
        omega
      · have := mt (parity small).mpr is
        omega
      · rv_fact
        exact one
      · rv_fact

end

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish {u : Nat → Word} {heap : Memory} {a : Word} (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32)) (host : Host p lib cell heap)
    (code : Linked p CoreHeaderRV64.image heap) (u2 : u 2 = r 2 - 32#64) (u6 : u 6 = cell)
    (kept : Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r)
    (s1 : readLE heap (r 2 - 8#64) 8 = r 1)
    (sg : readLE heap (r 2 - 24#64) 8 = readLE heap cell 8)
    (changes : Changes [(r 2 - 32#64, 32)] m heap) (u10 : u 10 = a) :
    Leads p lib ⟨coreRV64GetAncestorBase + 170#64, u, heap⟩ (Found r m a) := by
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code' := code .getAncestor
  rv_run code'
  rv_run code'
  rv_return

set_option maxRecDepth 65536 in
/-- Every round ends or leads to a lower entry. -/
private theorem onward (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32)) {e : Word × BlockHeader}
    {rest : Branch} (lt : h < rest.length) {heap : Memory} :
    Onward p lib cell r m e rest h heap (Found r m (rest.below h).tip) := by
  generalize size : rest.length = n
  induction n using Nat.strong_induction_on generalizing e rest with | h n ih
  subst size
  have step (v : Nat → Word) (walk : Walk p lib cell r m e rest h v heap)
      (v15 : v 15 = BitVec.ofNat 64 (rest.length - 1)) :
      Leads p lib ⟨coreRV64GetAncestorBase + 156#64, v, heap⟩
        (Found r m (rest.below h).tip) := by
    have walk' := walk
    obtain ⟨host, code, chain, u2, u6, u11, u16, u17, kept, s1, sg, changes⟩ := walk'
    have code' := code .getAncestor
    have small := chain.1.small
    obtain ⟨shown, fixed⟩ := chain.1.links
    have previous := chain.1.previous
    cases rest with
    | nil => exact absurd lt (Nat.not_lt_zero _)
    | cons f rest =>
      clear changes
      have on := ih rest.length (by simp) (e := f) (rest := rest)
      have live := host.live (a := f.1) (by have := chain.2.1.links.shown; region)
      rv_run code' 38 170
      refine leads_branch (fun none => absurd none live) fun _ => ?_
      rv_run code' 38 170
      rw [List.length_cons, Nat.add_sub_cancel]
      have changes := walk.changes
      have chain := chain.2
      rw [List.length_cons] at small lt
      refine leads_branch (fun more => ?_) fun last => ?_
      · rw [toInt_small (by omega), toInt_small (by omega)] at more
        rw [below_cons (by omega)]
        refine front (on (by omega) rfl) ?_ (by omega) ?_
        · constructor <;> rv_fact
          rfl
        · rv_fact
          rfl
      · rw [toInt_small (by omega), toInt_small (by omega)] at last
        rv_run code' 170
        refine finish link stack host code ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact
        rw [show h = (f :: rest).length - 1 by rw [List.length_cons]; omega, below_top]
  refine ⟨fun v walk v10 v13 v14 v15 => ?_, step⟩
  have walk' := walk
  obtain ⟨host, code, chain, u2, u6, u11, u16, u17, kept, s1, sg, changes⟩ := walk'
  have code' := code .getAncestor
  have small := chain.1.small
  have lower := skipHeight_lt (h := rest.length) (by omega)
  rv_run code' 156 170 38 52 136
  refine leads_branch (fun same => ?_) fun other => ?_
  · have same : h = skipHeight rest.length := (ofNat_same (by omega) (by omega)).mp same
    refine finish link stack host code ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact
    rw [same]
  have other : h ≠ skipHeight rest.length := fun eq => other (congrArg (BitVec.ofNat 64) eq)
  generalize target : skipHeight rest.length = s at lower v10 v14 other
  rv_run code' 156 170 38 52 136
  refine leads_branch (fun above => ?_) fun lower => ?_
  · rw [toInt_small (by omega), toInt_small (by omega)] at above
    refine step _ ?_ ?_
    · constructor <;> rv_fact
    · rv_fact
  · rw [toInt_small (by omega), toInt_small (by omega)] at lower
    obtain ⟨f, tail, split⟩ : ∃ f tail, rest.below s = f :: tail := by
      refine List.exists_cons_of_length_pos ?_
      rw [length_below (by omega)]
      omega
    have size : tail.length = s := by
      have := length_below (es := rest) (h := s) (by omega)
      rw [split, List.length_cons] at this
      omega
    have on := ih tail.length (by omega) (e := f) (rest := tail) (by omega) rfl
    rw [← below_cons (e := f) (by omega), ← split, below_below (by omega) (by omega)] at on
    have chain := chain.2.below s
    rw [split] at chain v10
    have changes := walk.changes
    rv_run code' 156 170 38 52 136
    refine leads_branch (fun near => ?_) fun far => ?_
    · rv_run code' 38
      refine front on ?_ (by omega) ?_
      · constructor <;> rv_fact
        rfl
      · rv_fact
        rw [size]
    · have three : 3 ≤ s := by
        by_contra low
        have : s = 1 ∨ s = 2 := by omega
        rcases this with rfl | rfl
        · refine far (le_trans (b := 0) (by decide) ?_)
          have := skipHeight_lt (h := rest.length - 1) (by omega)
          rw [toInt_small (by omega)]
          omega
        · refine far (le_trans (b := 0) (by decide) ?_)
          have := skipHeight_lt (h := rest.length - 1) (by omega)
          rw [toInt_small (by omega)]
          omega
      rv_run code' 156 170 38 52 136
      refine leads_branch (fun near => ?_) fun far => ?_
      · refine step _ ?_ ?_
        · constructor <;> rv_fact
        · rv_fact
      · have one := less 1 18446744073709551615 rfl (by omega : 1 ≤ s) (by omega)
        rv_run code' 52 136
        refine leads_branch (fun is => ?_) fun is => ?_
        · refine even on ?_ ?_ (by omega) ?_ ?_
          · constructor <;> rv_fact
            rfl
          · rw [size]
            exact (parity (by omega)).mp is
          · rv_fact
            rw [size]
            exact one
          · rv_fact
            rw [size]
        · refine odd on ?_ ?_ (by omega) ?_ ?_
          · constructor <;> rv_fact
            rfl
          · have := mt (parity (by omega)).mpr is
            omega
          · rv_fact
            rw [size]
            exact one
          · rv_fact
            rw [size]

set_option maxRecDepth 65536 in
/-- `GetAncestor` returns the entry at the height A1 of the branch whose tip
is A0. The height is not above the tip. -/
theorem leads_getAncestor (host : Host p lib cell m) (code : Linked p CoreHeaderRV64.image m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32))
    (chain : BranchAt p es m) (tip : r 10 = es.tip) (target : r 11 = BitVec.ofNat 64 h)
    (lt : h < es.length) :
    Leads p lib ⟨coreRV64GetAncestorBase, r, m⟩
      (Returned ⟨coreRV64GetAncestorBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = (es.below h).tip) := by
  cases es with
  | nil => exact absurd lt (Nat.not_lt_zero _)
  | cons e rest =>
    have small := chain.1.small
    obtain ⟨shown, fixed⟩ := chain.1.links
    have height := chain.1.height
    have host' := host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
    have code' := code .getAncestor
    rw [Branch.tip] at tip
    rv_run code' 38 170
    rw [List.length_cons] at lt
    rw [narrow_ofNat, signed_small small]
    refine leads_branch (fun above => ?_) fun _ => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at above
      omega
    rv_run code' 38 170
    refine leads_branch (fun negative => ?_) fun _ => ?_
    · rw [toInt_small (by omega)] at negative
      omega
    rv_run code' 38 170
    refine leads_branch (fun top => ?_) fun lower => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at top
      rv_run code' 170
      refine finish link stack host code ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rv_fact
      rw [show h = (e :: rest).length - 1 by rw [List.length_cons]; omega, below_top]
      rfl
    · rw [toInt_small (by omega), toInt_small (by omega)] at lower
      rv_run code' 38
      rw [below_cons (by omega)]
      refine front (onward link stack (e := e) (cell := cell) (by omega)) ?_ (by omega) ?_
      · constructor <;> rv_fact
      · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
