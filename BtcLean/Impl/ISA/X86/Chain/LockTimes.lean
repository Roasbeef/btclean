import BtcLean.Impl.ISA.RV64.Chain.Stamp
import BtcLean.Impl.ISA.X86.Chain.LockSort
import BtcLean.Impl.ISA.X86.Chain.SortTimes

/-!
  # The block times in Core's sequence locks on x86-64

  `SequenceLocks` copies the times of the previous block and of up to ten
  blocks below it to the stack and sorts them. This is the inlined median time
  past, see `MedianTimePast`.

  Checked claims:
  * `gather`: the function collects the times.
  * `sorting`: from the collected times the function returns the result.
-/

namespace BtcLean.Impl.ISA.X86.Chain.LockTimes

open BtcLean.Consensus (median)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt EntryAt Given LockFits Times Round slots stamp
  eighth)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide LockSort

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {b : Word} {n y : Nat} {l : Int × Int} {a : Word} {es : Branch} {lo : Nat} {xs : List Nat}

/-- The frame while the function collects the times from the index `lo`. -/
structure Gathering (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (b : Word)
    (n y : Nat) (l : Int × Int) (a : Word) (es : Branch) (lo : Nat) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked p CoreConnectAMD64.image heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 184#64
  /-- The place of the last time. -/
  u14 : u 14 = r 4 - 152#64 + BitVec.ofNat 64 (8 * lo)
  /-- The end of the array. -/
  u13 : u 13 = r 4 - 64#64
  /-- The block. -/
  u3 : u 3 = a
  /-- The direction flag. -/
  df : Forward u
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
  /-- The times. -/
  times : Times heap (r 4 - 152#64) (stamp es) lo 11

/-- What follows the last time. -/
abbrev Rest (p : Permissions) (lib : Library) (fs : Word) (r : Nat → Word) (m : Memory)
    (b : Word) (n y : Nat) (l : Int × Int) (a : Word) (es : Branch) (lo : Nat)
    (post : State → Prop) : Prop :=
  ∀ u g heap, Gathering p fs r m b n y l a es lo u heap →
    u 5 = r 4 - 152#64 + BitVec.ofNat 64 (8 * (lo + 1)) → (u 12).setWidth 8 = 0#8 →
    Leads p lib ⟨coreAMD64SequenceLocksBase + 124#64, u, g, heap, fs⟩ post

set_option maxRecDepth 65536 in
/-- The function stores the time for the index `j`. -/
private theorem step {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (host : Host p lib fs) (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (own : Owned (reads p) (writes p) 4 (b, 4 * n)) (value : stamp es j = e.2.time.toNat)
    (few : j < 11) {u : Nat → Word} {g : Flags} {heap : Memory}
    (frame : Gathering p fs r m b n y l a es (j + 1) u heap)
    (chain : EntryAt (user p) e.1 e.2 rest m) (live : rest.tip = 0#64 ↔ rest = [])
    (u0 : u 0 = e.1) (u2 : u 2 = BitVec.ofNat 64 (10 - j))
    (last : j = 0 ∨ rest = [] → Rest p lib fs r m b n y l a es j post)
    (more : 0 < j → rest ≠ [] → ∀ u g heap, Gathering p fs r m b n y l a es j u heap →
      u 0 = rest.tip → u 2 = BitVec.ofNat 64 (11 - j) →
      Leads p lib ⟨coreAMD64SequenceLocksBase + 80#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64SequenceLocksBase + 80#64, u, g, heap, fs⟩ post := by
  obtain ⟨code, u4, u14, u13, u3, df, low, late, s15, s14, s13, s12, s5, s3, sg, back, changes,
    links, level, height, fits, times⟩ := frame
  have code' := code .sequenceLocks
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨blockShown, blockFixed⟩ := links.user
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
  x_run code' 80 124
  simp only [down, word, count, wide_small (show 11 - j < 2 ^ 32 by omega),
    toInt_small32 (show 11 - j < 2 ^ 31 by omega)] at code ⊢
  have test : ((if ((11 - j : Nat) : Int) ≤ 10 then 1#8 else 0#8) &&&
      if rest.tip = 0#64 then 0#8 else 1#8) = if 0 < j ∧ rest ≠ [] then 1#8 else 0#8 := by
    have enough : ((11 - j : Nat) : Int) ≤ 10 ↔ 0 < j := by
      clear * - few
      omega
    simp only [live, enough]
    clear * -
    split_ifs <;> first | rfl | tauto
  rw [test]
  clear test
  have first : readLE m (a + 24#64) 4 = BitVec.ofNat 64 y := by
    rw [← level]
    x_fact
  by_cases go : 0 < j ∧ rest ≠ []
  · rw [ite_eq_left go, ite_eq_right (by decide)]
    refine more go.1 go.2 _ _ _ ?_ ?_ ?_
    · clear go last more value
      constructor
      case times => simpa only [subLiteral] using stored
      all_goals clear stored; x_fact
    all_goals x_fact
  · rw [ite_eq_right go, ite_eq_left rfl]
    refine last ?_ _ _ _ ?_ ?_ ?_
    · rcases Nat.eq_zero_or_pos j with zero | pos
      · exact .inl zero
      · exact .inr (Decidable.byContradiction fun some => go ⟨pos, some⟩)
    · clear go last more value
      constructor
      case times => simpa only [subLiteral] using stored
      all_goals clear stored; x_fact
    · x_fact
    · simp only [↓readPut]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide),
        BitVec.setWidth_setWidth_of_le _ (by decide), blend_read_8]

set_option maxRecDepth 65536 in
/-- The function collects the time for the index `j` and those below it. -/
theorem gather {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (host : Host p lib fs) (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (own : Owned (reads p) (writes p) 4 (b, 4 * n)) (at_ : es.drop (10 - j) = e :: rest)
    (few : j < 11) (next : Rest p lib fs r m b n y l a es (11 - min 11 es.length) post)
    {u : Nat → Word} {g : Flags} {heap : Memory}
    (frame : Gathering p fs r m b n y l a es (j + 1) u heap)
    (chain : BranchAt (user p) (e :: rest) m) (u0 : u 0 = e.1)
    (u2 : u 2 = BitVec.ofNat 64 (10 - j)) :
    Leads p lib ⟨coreAMD64SequenceLocksBase + 80#64, u, g, heap, fs⟩ post := by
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
  have live : rest.tip = 0#64 ↔ rest = [] := by
    cases rest with
    | nil => exact iff_of_true rfl rfl
    | cons d rest =>
      exact iff_of_false (host.live (a := d.1) (by have := chain.2.1.links.user.1; region))
        (List.cons_ne_nil _ _)
  refine step host stack own value few frame chain.1 live u0 u2 (fun last => ?_)
    fun pos some u g heap frame u0 u2 => ?_
  · rw [show 11 - min 11 es.length = j by
      rcases last with rfl | rfl
      · omega
      · rw [List.length_nil] at size
        omega] at next
    exact next
  · obtain ⟨d, rest, rfl⟩ := List.exists_cons_of_ne_nil some
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine ih i (Nat.lt_succ_self i) ?_ (by omega) frame chain.2 u0
      (u2.trans (congrArg _ (by omega)))
    rw [show 10 - i = 10 - (i + 1) + 1 by omega, ← List.drop_drop, at_]
    rfl

set_option maxRecDepth 65536 in
/-- The function sorts the collected times. -/
theorem sorting (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4584#64, 4584))
    (top : Shown (reads p) 8 (r 4, 8)) (few : lo < 11)
    (perm : (slots (stamp es) lo 11).Perm xs) :
    Rest p lib fs r m b n y l a es lo (Told r f m fs b n y l (median xs)) := by
  intro u g heap frame u5 u12
  have small : ∀ j, stamp es j < 2 ^ 32 := by
    intro j
    rw [stamp]
    cases es.headers[10 - j]? with
    | none => decide
    | some x => exact x.time.toNat_lt
  obtain ⟨code, u4, u14, u13, u3, df, low, late, s15, s14, s13, s12, s5, s3, sg, back, changes,
    links, level, height, fits, times⟩ := frame
  have code' := code .sequenceLocks
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨blockShown, blockFixed⟩ := links.user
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
  x_run code' 376
  simp only [size, amount] at code ⊢
  refine leads_branch (fun none => absurd none apart) fun _ => ?_
  have code' := code .sequenceLocks
  x_run code' 376
  have short : (r 4 + 18446744073709551552#64 -
      (r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * lo)))).toInt ≤ (128#64).toInt := by
    rw [size, toInt_small (by omega), toInt_small (by omega)]
    omega
  x_call leads_sortTimes host code with q heap' changes' _
  clear short size amount apart
  have times := (times.keep (rs := [(r 4 - 192#64, 8), (r 4 - 184#64, 8)]) (by region)
    fun j le lt => clear_cons (by clear * - lt; region) (clear_cons (by clear * - lt; region)
      clear_nil)).keep changes' fun j le lt => clear_cons (by clear * - lt; region) clear_nil
  have code' := code .sequenceLocks
  x_run code' 503
  refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
  swap
  · rw [toInt_small (by omega)]
    omega
  by_cases one : lo = 10
  · subst one
    have code' := code .sequenceLocks
    x_run code' 376
    refine finish (a := a) host link stack top ?_ few times (fun j le lt => by omega) perm small
    clear times
    constructor <;> x_fact
  · have other : r 4 + (18446744073709551464#64 + BitVec.ofNat 64 (8 * (lo + 1))) ≠
        r 4 + 18446744073709551552#64 := by
      clear * - few one
      bv_omega
    have round : Round (r 4 - 152#64) xs lo (lo + 1) (stamp es) heap' :=
      ⟨times, fun j le lt => by omega, perm, small⟩
    clear times small perm start
    x_run code' 376 512
    refine leads_branch (fun none => absurd none other) fun _ => ?_
    refine rounds (a := a) host link stack top (Nat.lt_succ_self lo) (by omega) _ _ _ _ ?_ round ?_
    · clear round
      constructor <;> x_fact
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.LockTimes
