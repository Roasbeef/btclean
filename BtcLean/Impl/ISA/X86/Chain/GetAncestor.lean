import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The search for an ancestor in Core on x86-64

  Checked claims:
  * `leads_getAncestor`: the function returns the entry of the branch at the
    wanted height.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {es : Branch} {h : Nat}

/-- The function has returned the ancestor. -/
private abbrev Found (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (a : Word) :
    State → Prop :=
  Returned saved ⟨coreAMD64GetAncestorBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ => q 0 = a

/-- The frame during the walk. -/
private structure Walk (p : Permissions) (lib : Library) (fs : Word) (r : Nat → Word)
    (m : Memory) (e : Word × BlockHeader) (rest : Branch) (h : Nat) (u : Nat → Word)
    (heap : Memory) : Prop where
  code : Linked p CoreHeaderAMD64.image heap
  chain : BranchAt (user p) (e :: rest) heap
  u4 : u 4 = r 4 - 24#64
  u7 : u 7 = e.1
  u8 : u 8 = BitVec.ofNat 64 h
  kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r
  sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 4 - 24#64, 24)] m heap

/-- Counting down in 32 bits. The code adds the negative number `c`. -/
private theorem less {a : Nat} (b c : Nat) (sum : b + c = 2 ^ 64) (le : b ≤ a) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 c).setWidth 32 = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

private theorem less_three {a : Nat} (le : 3 ≤ a) :
    BitVec.ofNat 32 a - 3#32 = BitVec.ofNat 32 (a - 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem parity (a : Nat) : (BitVec.ofNat 64 a).setWidth 8 &&& 1#8 = 0#8 ↔ a % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change _ &&& 1 = 0 ↔ _
  rw [Nat.and_one_is_mod]
  omega

private theorem low_small {a : Nat} (small : a < 2 ^ 31) : lowClear a < 2 ^ 31 :=
  lt_of_le_of_lt Nat.and_le_left small

/-- The computation for an even height. -/
private theorem even_skip {n : Nat} (even : n % 2 = 0) (some : 2 ≤ n) (small : n < 2 ^ 31) :
    (BitVec.ofNat 32 (n - 1) &&& BitVec.ofNat 32 n).setWidth 64 =
      BitVec.ofNat 64 (skipHeight n) := by
  rw [skipHeight, ite_eq_right (by omega), ite_eq_right (by omega), BitVec.and_comm,
    ← BitVec.ofNat_and]
  exact wide_small (lt_trans (low_small small) (by decide))

private theorem clear {a : Nat} (small : a < 2 ^ 31) :
    (BitVec.ofNat 64 a + 18446744073709551615#64).setWidth 32 &&& BitVec.ofNat 32 a =
      BitVec.ofNat 32 (lowClear a) := by
  cases a with
  | zero => decide
  | succ a =>
    rw [less 1 18446744073709551615 rfl (by omega), BitVec.and_comm, ← BitVec.ofNat_and]
    rfl

/-- The computation for an odd height. -/
private theorem odd_skip {n : Nat} (odd : n % 2 = 1) (some : 3 ≤ n) (small : n < 2 ^ 31) :
    (((((BitVec.ofNat 32 (n - 2) &&& BitVec.ofNat 32 (n - 1)).setWidth 64 +
        18446744073709551615#64).setWidth 32 &&&
      (BitVec.ofNat 32 (n - 2) &&& BitVec.ofNat 32 (n - 1))) + 1#32).setWidth 64) =
      BitVec.ofNat 64 (skipHeight n) := by
  have first : lowClear (n - 1) ≤ n - 1 := Nat.and_le_left
  have second : lowClear (lowClear (n - 1)) ≤ lowClear (n - 1) := Nat.and_le_left
  rw [skipHeight, ite_eq_right (by omega), ite_eq_left odd,
    BitVec.and_comm (BitVec.ofNat 32 (n - 2)), ← BitVec.ofNat_and,
    show (n - 1) &&& (n - 2) = lowClear (n - 1) from rfl, wide_small (by omega),
    clear (by omega), show 1#32 = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
  exact wide_small (by omega)

/-- The code behind an entry whose second pointer is known, at the jump to the
second pointer and at the step to the previous entry. -/
private def Onward (p : Permissions) (lib : Library) (fs : Word) (r : Nat → Word)
    (m : Memory) (e : Word × BlockHeader) (rest : Branch) (h : Nat) (heap : Memory)
    (post : State → Prop) : Prop :=
  (∀ v g, Walk p lib fs r m e rest h v heap →
    v 0 = BitVec.ofNat 64 (rest.length - 1) →
    v 1 = BitVec.ofNat 64 (skipHeight (rest.length - 1)) →
    v 2 = (rest.below (skipHeight rest.length)).tip →
    v 6 = BitVec.ofNat 64 (skipHeight rest.length) →
    Leads p lib ⟨coreAMD64GetAncestorBase + 126#64, v, g, heap, fs⟩ post) ∧
  ∀ v g, Walk p lib fs r m e rest h v heap →
    v 0 = BitVec.ofNat 64 (rest.length - 1) →
    Leads p lib ⟨coreAMD64GetAncestorBase + 176#64, v, g, heap, fs⟩ post

section
variable {e : Word × BlockHeader} {rest : Branch} {u : Nat → Word} {g : Flags} {heap : Memory}
  {post : State → Prop} (on : Onward p lib fs r m e rest h heap post)
  (walk : Walk p lib fs r m e rest h u heap)

include on walk

set_option maxRecDepth 65536 in
/-- The test of the second pointer. -/
private theorem load (u0 : u 0 = BitVec.ofNat 64 (rest.length - 1))
    (u1 : u 1 = BitVec.ofNat 64 (skipHeight (rest.length - 1)))
    (u6 : u 6 = BitVec.ofNat 64 (skipHeight rest.length)) :
    Leads p lib ⟨coreAMD64GetAncestorBase + 117#64, u, g, heap, fs⟩ post := by
  obtain ⟨code, chain, u4, u7, u8, kept, sg, changes⟩ := walk
  obtain ⟨shown, fixed⟩ := chain.1.links.user
  have skip := chain.1.skip
  have code' := code .getAncestor
  x_run code' 126 176
  refine leads_branch (fun none => ?_) fun some => ?_
  · refine on.2 _ _ ?_ ?_
    · constructor <;> x_fact
    · x_fact
  · refine on.1 _ _ ?_ ?_ ?_ ?_ ?_
    · constructor <;> x_fact
    · x_fact
    · x_fact
    · x_fact
      exact skip.resolve_left some
    · x_fact

set_option maxRecDepth 65536 in
/-- The case of the height one. -/
private theorem last (one : rest.length = 1) :
    Leads p lib ⟨coreAMD64GetAncestorBase + 160#64, u, g, heap, fs⟩ post := by
  obtain ⟨code, chain, u4, u7, u8, kept, sg, changes⟩ := walk
  obtain ⟨shown, fixed⟩ := chain.1.links.user
  have skip := chain.1.skip
  have code' := code .getAncestor
  x_run code' 126 176
  refine leads_branch (fun none => ?_) fun some => ?_
  · x_run code' 176
    refine on.2 _ _ ?_ ?_
    · constructor <;> x_fact
    · x_fact
      rw [one]
  · refine on.1 _ _ ?_ ?_ ?_ ?_ ?_
    · constructor <;> x_fact
    · x_fact
      rw [one]
    · x_fact
      rw [one]
      rfl
    · x_fact
      exact skip.resolve_left some
    · x_fact
      rw [one]
      rfl

set_option maxRecDepth 65536 in
/-- The second pointer below the previous entry. -/
private theorem below (some : 2 ≤ rest.length)
    (u2 : u 2 = BitVec.ofNat 64 (rest.length - 1)) (u0 : u 0 = BitVec.ofNat 64 rest.length)
    (u6 : u 6 = BitVec.ofNat 64 (skipHeight rest.length)) :
    Leads p lib ⟨coreAMD64GetAncestorBase + 85#64, u, g, heap, fs⟩ post := by
  have walk' := walk
  obtain ⟨code, chain, u4, u7, u8, kept, sg, changes⟩ := walk'
  have small := chain.1.small
  have code' := code .getAncestor
  have two := less 2 18446744073709551614 rfl some
  have down_two : rest.length - 2 = rest.length - 1 - 1 := by omega
  have down_three : rest.length - 3 = rest.length - 1 - 2 := by omega
  x_run code' 117
  rw [narrow_ofNat]
  refine leads_branch (fun last => ?_) fun more => ?_
  · have last : rest.length = 2 := by
      have := congrArg BitVec.toNat last
      rw [toNat_small32 (by omega)] at this
      change _ = 1 at this
      omega
    x_run code' 117
    refine load on ?_ ?_ ?_ ?_
    · constructor <;> x_fact
    all_goals x_fact
    all_goals rw [last]
    rfl
  · have more : rest.length ≠ 2 := fun eq => more (by rw [eq])
    x_run code' 117
    simp only [parity]
    refine leads_branch (fun even => ?_) fun odd => ?_
    · x_run code' 117
      refine load on ?_ ?_ ?_ ?_
      · constructor <;> x_fact
      · x_fact
        rw [narrow_ofNat]
        exact wide_small (by omega)
      · x_fact
        rw [two, narrow_ofNat, down_two]
        exact even_skip (n := rest.length - 1) even (by omega) (by omega)
      · x_fact
    · x_run code' 117
      refine load on ?_ ?_ ?_ ?_
      · constructor <;> x_fact
      · x_fact
        rw [narrow_ofNat]
        exact wide_small (by omega)
      · x_fact
        rw [two, narrow_ofNat, less_three (by omega), down_two, down_three]
        exact odd_skip (n := rest.length - 1) (by omega) (by omega) (by omega)
      · x_fact

set_option maxRecDepth 65536 in
/-- A height of at least two. -/
private theorem more (some : 2 ≤ rest.length) (u0 : u 0 = BitVec.ofNat 64 rest.length) :
    Leads p lib ⟨coreAMD64GetAncestorBase + 61#64, u, g, heap, fs⟩ post := by
  have walk' := walk
  obtain ⟨code, chain, u4, u7, u8, kept, sg, changes⟩ := walk'
  have small := chain.1.small
  have one := less 1 18446744073709551615 rfl (show 1 ≤ rest.length by omega)
  have two := less 2 18446744073709551614 rfl some
  have code' := code .getAncestor
  x_run code' 85
  simp only [parity, narrow_ofNat]
  refine leads_branch (fun even => ?_) fun odd => ?_
  · refine below on ?_ some ?_ ?_ ?_
    · constructor <;> x_fact
    · x_fact
      rw [one]
      exact wide_small (by omega)
    · x_fact
    · x_fact
      rw [one]
      exact even_skip even some small
  · x_run code' 85
    refine below on ?_ some ?_ ?_ ?_
    · constructor <;> x_fact
    · x_fact
      rw [one]
      exact wide_small (by omega)
    · x_fact
    · x_fact
      rw [one, two]
      exact odd_skip (by omega) (by omega) small

set_option maxRecDepth 65536 in
/-- The start of a round. The compiler wrote the test twice. -/
private theorem front {pc : Word} (some : 1 ≤ rest.length)
    (u0 : u 0 = BitVec.ofNat 64 rest.length)
    (at_ : pc = coreAMD64GetAncestorBase + 56#64 ∨ pc = coreAMD64GetAncestorBase + 152#64) :
    Leads p lib ⟨pc, u, g, heap, fs⟩ post := by
  have last := fun u g walk => last (u := u) (g := g) on walk
  have more := fun u g walk => more (u := u) (g := g) on walk
  have walk' := walk
  obtain ⟨code, chain, u4, u7, u8, kept, sg, changes⟩ := walk'
  have small := chain.1.small
  have code' := code .getAncestor
  have single (h : BitVec.ofNat 32 rest.length = 1#32) : rest.length = 1 := by
    have := congrArg BitVec.toNat h
    rwa [toNat_small32 (by omega)] at this
  have several (h : ¬BitVec.ofNat 32 rest.length = 1#32) : 2 ≤ rest.length := by
    have : rest.length ≠ 1 := fun eq => h (by rw [eq])
    omega
  rcases at_ with rfl | rfl
  · x_run code' 61 160
    rw [narrow_ofNat]
    exact leads_branch (fun h => last _ _ walk (single h)) fun h => more _ _ walk (several h) u0
  · x_run code' 61 160
    rw [narrow_ofNat]
    refine leads_branch (fun h => ?_) fun h => more _ _ walk (several h) u0
    x_run code' 160
    exact last _ _ walk (single h)

end

set_option maxRecDepth 65536 in
/-- The return. -/
private theorem finish {u : Nat → Word} {g : Flags} {heap : Memory} {a : Word}
    (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (code : Linked p CoreHeaderAMD64.image heap) (u4 : u 4 = r 4 - 24#64)
    (kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r)
    (sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8)
    (changes : Changes [(r 4 - 24#64, 24)] m heap) (u2 : u 2 = a) :
    Leads p lib ⟨coreAMD64GetAncestorBase + 200#64, u, g, heap, fs⟩ (Found r f m fs a) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getAncestor
  x_run code'
  x_run code'
  x_return

set_option maxRecDepth 65536 in
/-- Every round ends or leads to a lower entry. -/
private theorem onward (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24))
    (top : Shown (reads p) 8 (r 4, 8)) {e : Word × BlockHeader}
    {rest : Branch} (lt : h < rest.length) {heap : Memory} :
    Onward p lib fs r m e rest h heap (Found r f m fs (rest.below h).tip) := by
  generalize size : rest.length = n
  induction n using Nat.strong_induction_on generalizing e rest with | h n ih
  subst size
  have step (v : Nat → Word) (g : Flags) (walk : Walk p lib fs r m e rest h v heap)
      (v0 : v 0 = BitVec.ofNat 64 (rest.length - 1)) :
      Leads p lib ⟨coreAMD64GetAncestorBase + 176#64, v, g, heap, fs⟩
        (Found r f m fs (rest.below h).tip) := by
    have walk' := walk
    obtain ⟨code, chain, u4, u7, u8, kept, sg, changes⟩ := walk'
    have code' := code .getAncestor
    have small := chain.1.small
    obtain ⟨shown, fixed⟩ := chain.1.links.user
    have previous := chain.1.previous
    cases rest with
    | nil => exact absurd lt (Nat.not_lt_zero _)
    | cons b rest =>
      clear changes
      have on := ih rest.length (by simp) (e := b) (rest := rest)
      have live := host.live (a := b.1) (by have := chain.2.1.links.user.1; region)
      rw [Branch.tip] at previous
      x_run code' 56 200
      refine leads_branch (fun none => absurd none live) fun _ => ?_
      rw [List.length_cons, Nat.add_sub_cancel] at v0
      x_run code' 56 200
      have changes := walk.changes
      have chain := chain.2
      rw [List.length_cons] at small lt
      simp only [narrow_ofNat, toInt_small32 (show h < 2 ^ 31 by omega),
        toInt_small32 (show rest.length < 2 ^ 31 by omega)]
      refine leads_branch (fun more => ?_) fun last => ?_
      · rw [below_cons (by omega)]
        refine front (on (by omega) rfl) ?_ (by omega) ?_ (.inl rfl)
        · constructor <;> x_fact
        · x_fact
      · x_run code' 200
        refine finish host link df stack top code ?_ ?_ ?_ ?_ ?_ <;> x_fact
        rw [show h = (b :: rest).length - 1 by rw [List.length_cons]; omega, below_top]
        rfl
  refine ⟨fun v g walk v0 v1 v2 v6 => ?_, step⟩
  have walk' := walk
  obtain ⟨code, chain, u4, u7, u8, kept, sg, changes⟩ := walk'
  have code' := code .getAncestor
  have small := chain.1.small
  have lower := skipHeight_lt (h := rest.length) (by omega)
  x_run code' 147 176 200
  rw [narrow_ofNat, narrow_ofNat]
  refine leads_branch (fun same => ?_) fun other => ?_
  · have same : h = skipHeight rest.length := by
      have := congrArg BitVec.toNat same
      rwa [toNat_small32 (by omega), toNat_small32 (by omega)] at this
    refine finish host link df stack top code ?_ ?_ ?_ ?_ ?_ <;> x_fact
    rw [same]
  have other : h ≠ skipHeight rest.length := fun eq => other (by rw [eq])
  generalize target : skipHeight rest.length = s at lower v2 v6 other
  x_run code' 147 176 200
  simp only [toInt_small32 (show h < 2 ^ 31 by omega),
    toInt_small32 (show s < 2 ^ 31 by omega)]
  refine leads_branch (fun above => ?_) fun lower => ?_
  · refine step _ _ ?_ ?_
    · constructor <;> x_fact
    · x_fact
  · obtain ⟨b, tail, split⟩ : ∃ b tail, rest.below s = b :: tail := by
      refine List.exists_cons_of_length_pos ?_
      rw [length_below (by omega)]
      omega
    have size : tail.length = s := by
      have := length_below (es := rest) (h := s) (by omega)
      rw [split, List.length_cons] at this
      omega
    have on := ih tail.length (by omega) (e := b) (rest := tail) (by omega) rfl
    rw [← below_cons (e := b) (by omega), ← split, below_below (by omega) (by omega)] at on
    have chain := chain.2.below s
    rw [split] at chain v2
    have jump (v : Nat → Word) (g : Flags) (walk : Walk p lib fs r m e rest h v heap)
        (v2 : v 2 = b.1) (v6 : v 6 = BitVec.ofNat 64 s) :
        Leads p lib ⟨coreAMD64GetAncestorBase + 147#64, v, g, heap, fs⟩
          (Found r f m fs (rest.below h).tip) := by
      clear code u4 u7 u8 kept sg changes
      obtain ⟨code, _, u4, u7, u8, kept, sg, changes⟩ := walk
      have code' := code .getAncestor
      x_run code' 152
      refine front on ?_ (by omega) ?_ (.inr rfl)
      · constructor <;> x_fact
      · x_fact
        rw [size, narrow_ofNat]
        exact wide_small (by omega)
    x_run code' 147 176 200
    refine leads_branch (fun _ => ?_) fun _ => ?_
    · refine jump _ _ ?_ ?_ ?_
      · constructor <;> x_fact
      all_goals x_fact
      rfl
    · x_run code' 147 176 200
      refine leads_branch (fun _ => ?_) fun _ => ?_
      · refine step _ _ ?_ ?_
        · constructor <;> x_fact
        · x_fact
      · refine jump _ _ ?_ ?_ ?_
        · constructor <;> x_fact
        all_goals x_fact
        rfl

set_option maxRecDepth 65536 in
/-- `GetAncestor` returns the entry at the height RSI of the branch whose tip
is RDI. The height is not above the tip. -/
theorem leads_getAncestor (host : Host p lib fs) (code : Linked p CoreHeaderAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (chain : BranchAt (user p) es m) (tip : r 7 = es.tip)
    (target : (r 6).setWidth 32 = BitVec.ofNat 32 h) (lt : h < es.length) :
    Leads p lib ⟨coreAMD64GetAncestorBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64GetAncestorBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = (es.below h).tip) := by
  cases es with
  | nil => exact absurd lt (Nat.not_lt_zero _)
  | cons e rest =>
    have small := chain.1.small
    obtain ⟨shown, fixed⟩ := chain.1.links.user
    have height := chain.1.height
    obtain ⟨guard, guardFixed, keep, _, _⟩ := id host
    have code' := code .getAncestor
    rw [Branch.tip] at tip
    rw [List.length_cons] at lt
    x_run code' 56 200
    simp only [narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega), target,
      toInt_small32 (show h < 2 ^ 31 by omega)]
    refine leads_branch (fun negative => by omega) fun _ => ?_
    x_run code' 56 200
    simp only [target, narrow_ofNat, wide_small (show h < 2 ^ 32 by omega),
      toInt_small32 (show h < 2 ^ 31 by omega), toInt_small32 small]
    refine leads_branch (fun above => by omega) fun _ => ?_
    x_run code' 56 200
    simp only [toInt_small32 (show h < 2 ^ 31 by omega), toInt_small32 small]
    refine leads_branch (fun above => ?_) fun lower => ?_
    · x_run code' 200
      refine finish host link df stack top code ?_ ?_ ?_ ?_ ?_ <;> x_fact
      rw [show h = (e :: rest).length - 1 by rw [List.length_cons]; omega, below_top]
      rfl
    · x_run code' 56
      rw [below_cons (by omega)]
      refine front (onward host link df stack top (e := e) (by omega)) ?_ (by omega) ?_ (.inl rfl)
      · constructor <;> x_fact
      · x_fact

end BtcLean.Impl.ISA.X86.Chain
