import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Gathering
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.SortBlockTimes

/-!
  # The check of the median time in Core on x86-64

  The compiler inlined `CBlockIndex::GetMedianTimePast` into
  `ContextualCheckBlockHeader`. The sort is a function of its own.

  Checked claims:
  * `leads_median`: the function goes on exactly if the time of the header is
    after the median time of the previous blocks.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt EntryAt Times slots stamp slots_stamp eighth
  median_slots)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {fs a t : Word} {x last : BlockHeader} {rest es : Branch} {m heap : Memory}
  {r u : Nat → Word} {n : Nat} {g : Flags}

set_option maxRecDepth 65536 in
/-- The function stores the time for the index `j`. -/
private theorem step {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (host : Host p lib fs) (stack : Owned (reads p) (writes p) 16 (r 4 - 17208#64, 17208))
    (value : stamp es j = e.2.time.toNat) (few : j < 11) {u : Nat → Word} {g : Flags}
    {heap : Memory} (frame : Gathering p fs a n r m t es (j + 1) u heap)
    (chain : EntryAt (user p) e.1 e.2 rest m)
    (u0 : u 0 = e.1) (u2 : u 2 = BitVec.ofNat 64 (10 - j))
    (full : j = 0 → ∀ u g heap, Gathering p fs a n r m t es j u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 201#64, u, g, heap, fs⟩ post)
    (more : 0 < j → ∀ u g heap, Gathering p fs a n r m t es j u heap → u 0 = rest.tip →
      u 2 = BitVec.ofNat 64 (11 - j) →
      Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 196#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 160#64, u, g, heap, fs⟩ post := by
  obtain ⟨⟨⟨code, u4, u5, df, link, s5, s15, s14, s13, s12, s3, sg⟩, u3, u12, u13, u15, height,
    params⟩, u1, u14, first, times, changes, later⟩ := frame
  have code' := code.header .contextualCheckBlockHeader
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
  have stored := (times.keep (rs := [(r 4 - 784#64, 8)])
    (heap := storeLE 8 heap (r 4 - 784#64) (r 4 - 536#64 + BitVec.ofNat 64 (8 * j)))
    (by region) fun i le lt => clear_cons (by
      clear * - lt
      region) clear_nil).push (by decide) few
  simp only [subLiteral, BitVec.add_assoc] at stored
  clear times
  have count : (BitVec.ofNat 64 (10 - j)).setWidth 32 + 1#32 = BitVec.ofNat 32 (11 - j) := by
    clear * - few
    bv_omega
  x_run code' 196 201
  simp only [down, word, count, wide_small (show 11 - j < 2 ^ 32 by omega),
    toInt_small32 (show 11 - j < 2 ^ 31 by omega)] at code later ⊢
  have next : ∀ v g, v 0 = rest.tip → v 2 = BitVec.ofNat 64 (11 - j) →
      Keeps [1, 3, 4, 5, 12, 13, 14, 15] v u → Forward v →
      Leads p lib ⟨if 10 < ((11 - j : Nat) : Int) then
        coreAMD64ContextualCheckBlockHeaderBase + 201#64
          else coreAMD64ContextualCheckBlockHeaderBase + 196#64, v, g, storeLE 8 (storeLE 8 heap
        (r 4 + 18446744073709550832#64) (r 4 + (18446744073709551080#64 + BitVec.ofNat 64 (8 * j))))
          (r 4 + (18446744073709551080#64 + BitVec.ofNat 64 (8 * j)))
            (BitVec.ofNat 64 (stamp es j)), fs⟩ post := by
    intro v g v0 v2 kept forward
    have framed : Gathering p fs a n r m t es j v (storeLE 8 (storeLE 8 heap
        (r 4 + 18446744073709550832#64) (r 4 + (18446744073709551080#64 + BitVec.ofNat 64 (8 * j))))
          (r 4 + (18446744073709551080#64 + BitVec.ofNat 64 (8 * j)))
            (BitVec.ofNat 64 (stamp es j))) := by
      clear full more value
      refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
        ?_, by simpa only [subLiteral] using stored, ?_, later⟩ <;> clear stored
      all_goals x_fact
    refine leads_branch (fun all => ?_) fun some => ?_
    · exact full (by clear * - all few; omega) _ _ _ framed
    · exact more (by clear * - some few; omega) _ _ _ framed v0 v2
  exact next _ _ (by x_fact) (by x_fact) (by x_keeps) (by x_fact)

set_option maxRecDepth 65536 in
/-- The function collects the time for the index `j` and those below it. -/
private theorem gather {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (host : Host p lib fs) (stack : Owned (reads p) (writes p) 16 (r 4 - 17208#64, 17208))
    (at_ : es.drop (10 - j) = e :: rest) (few : j < 11)
    (next : ∀ u g heap, Gathering p fs a n r m t es (11 - min 11 es.length) u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 201#64, u, g, heap, fs⟩ post)
    {u : Nat → Word} {g : Flags} {heap : Memory}
    (frame : Gathering p fs a n r m t es (j + 1) u heap)
    (chain : BranchAt (user p) (e :: rest) m) (u0 : u 0 = e.1)
    (u2 : u 2 = BitVec.ofNat 64 (10 - j)) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 160#64, u, g, heap, fs⟩ post := by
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
  refine step host stack value few frame chain.1 u0 u2 (fun zero u g heap frame => ?_)
    fun pos u g heap frame u0 u2 => ?_
  · subst zero
    rw [show min 11 es.length = 11 by omega] at next
    exact next _ _ _ frame
  · have code' := frame.code.header .contextualCheckBlockHeader
    x_run code' 160 201
    cases rest with
    | nil =>
      rw [List.length_nil] at size
      rw [show 11 - min 11 es.length = j by omega] at next
      rw [Branch.tip, ite_eq_left rfl]
      exact next _ _ _ frame
    | cons f rest =>
      have live := host.live (a := f.1) (by have := chain.2.1.links.user.1; region)
      rw [Branch.tip, ite_eq_right live]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      refine ih i (Nat.lt_succ_self i) ?_ (by omega) frame chain.2 u0
        (u2.trans (congrArg _ (by omega)))
      rw [show 10 - i = 10 - (i + 1) + 1 by omega, ← List.drop_drop, at_]
      rfl

/-- The offset of the element in the middle. -/
private theorem middle : ∀ lo < 11, (BitVec.ofNat 64 (8 * (11 - lo)) >>> 63 +
    BitVec.ofNat 64 (11 - lo)).sshiftRight 1 <<< 3 = BitVec.ofNat 64 (8 * ((11 - lo) / 2)) := by
  decide

set_option maxRecDepth 65536 in
/-- The function sorts the times and compares the one in the middle with the time of
the header. -/
private theorem compare {lo : Nat} (host : Host p lib fs)
    (site : Site p H P a x last rest r m) (few : lo < 11)
    (perm : (slots (stamp es) lo 11).Perm
      ((es.headers.take medianTimeSpan).map fun x => x.time.toNat))
    (frame : Gathering p fs a (rest.length + 1) r m (BitVec.ofNat 64 x.time.toNat) es lo u heap) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 201#64, u, g, heap, fs⟩ fun t =>
      medianTimePast es.headers < x.time.toNat ∧ Midway p fs H P a x last rest r m 272#64 t ∨
        ¬medianTimePast es.headers < x.time.toNat ∧
          Midway p fs H P a x last rest r m 1624#64 t := by
  have small : ∀ j, stamp es j < 2 ^ 32 := by
    intro j
    rw [stamp]
    cases es.headers[10 - j]? with
    | none => decide
    | some x => exact x.time.toNat_lt
  have stack := site.stack
  have link' := site.link
  obtain ⟨⟨⟨code, u4, u5, df, link, s5, s15, s14, s13, s12, s3, sg⟩, u3, u12, u13, u15, height,
    params⟩, u1, u14, first, times, changes, later⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code.header .contextualCheckBlockHeader
  have other : r 4 - 536#64 + BitVec.ofNat 64 (8 * lo) ≠ r 4 - 448#64 := by
    clear * - few
    bv_omega
  simp only [subLiteral, BitVec.add_assoc] at other
  x_run code'
  refine leads_branch (fun same => absurd same other) fun _ => ?_
  x_run code'
  x_call leads_sortBlockTimes host code.header (b := r 4 - 536#64) (lo := lo) (w := stamp es)
    (space := ⟨by simp only [↓readPut]; region, by simp only [↓readPut]; region, by region,
      by simp only [↓readPut]; region⟩)
    (times := times.keep (rs := [(r 4 - 816#64, 24)]) (by region) fun j le lt => clear_cons (by
      clear * - lt
      region) clear_nil)
    (r7 := by simp only [↓readPut, subLiteral, BitVec.add_assoc])
    (r6 := by
      simp only [↓readPut, subLiteral, BitVec.add_assoc]
      rfl) with q out changes' ⟨w, times', sorted, perm'⟩
  have value : w (lo + (11 - lo) / 2) = medianTimePast es.headers :=
    median_slots sorted (perm'.trans perm) few
  have fits : w (lo + (11 - lo) / 2) < 2 ^ 32 := by
    have mem : w (lo + (11 - lo) / 2) ∈ slots w lo 11 :=
      List.mem_map.mpr ⟨_, List.mem_range'_1.mpr (by omega), rfl⟩
    obtain ⟨j, _, eq⟩ := List.mem_map.mp (perm'.subset mem)
    exact eq ▸ small j
  have word := times' (lo + (11 - lo) / 2) (Nat.le_add_right _ _) (by omega)
  have size : r 4 + 18446744073709551168#64 -
      (r 4 + (18446744073709551080#64 + BitVec.ofNat 64 (8 * lo))) =
        BitVec.ofNat 64 (8 * (11 - lo)) := by
    clear * - few
    bv_omega
  have amount := eighth (n := 11 - lo) (by omega)
  have half := middle lo few
  have place : r 4 + (18446744073709551080#64 + (BitVec.ofNat 64 (8 * lo) +
      BitVec.ofNat 64 (8 * ((11 - lo) / 2)))) =
        r 4 + 18446744073709551080#64 + BitVec.ofNat 64 (8 * (lo + (11 - lo) / 2)) := by
    rw [Nat.mul_add, BitVec.ofNat_add]
    simp only [BitVec.add_assoc]
  have few' : lo + (11 - lo) / 2 < 11 := by omega
  generalize lo + (11 - lo) / 2 = k at value fits word place few'
  clear times times' sorted perm perm' small
  have code' := code.header .contextualCheckBlockHeader
  x_run code' 272 1624
  rotate_left
  · rw [size, amount, half, place]
    region
  simp only [size, amount, half, place, word]
  clear word size amount half place
  have changed : Changes [(r 4 - 17208#64, 17208)] m out := by region
  have site := site.since changed later
  have busy : Busy p fs a (rest.length + 1) r m q out := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> x_fact
    all_goals x_fact
  have whole := x.time.toNat_lt
  rw [toInt_small (by omega), toInt_small (by omega), value]
  refine leads_branch (fun late => ?_) fun fine => ?_
  · exact .done (.inr ⟨by omega, rfl, rfl, busy.keeps (by dsimp only; x_keeps) (by x_fact), site,
      changed, later⟩)
  · exact .done (.inl ⟨by omega, rfl, rfl, busy.keeps (by dsimp only; x_keeps) (by x_fact), site,
      changed, later⟩)

set_option maxRecDepth 65536 in
/-- The second check. -/
theorem leads_median (host : Host p lib fs) (site : Site p H P a x last rest r m)
    (busy : Busy p fs a (rest.length + 1) r m u heap)
    (changed : Changes [(r 4 - 17208#64, 17208)] m heap) (later : Frozen (user p) m heap) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 132#64, u, g, heap, fs⟩ fun t =>
      medianTimePast (last :: rest.headers) < x.time.toNat ∧
          Midway p fs H P a x last rest r m 272#64 t ∨
        ¬medianTimePast (last :: rest.headers) < x.time.toNat ∧
          Midway p fs H P a x last rest r m 1624#64 t := by
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨object, _, _, _, time, _, _⟩ := site.header
  have ⟨shown, fixed⟩ := object.user
  have value : x.time.toBitVec.setWidth 64 = BitVec.ofNat 64 x.time.toNat :=
    (BitVec.ofNat_toNat 64 x.time.toBitVec).symm
  obtain ⟨⟨code, u4, u5, df, link, s5, s15, s14, s13, s12, s3, sg⟩, u3, u12, u13, u15, height,
    params⟩ := busy
  have code' := code.header .contextualCheckBlockHeader
  x_run code' 160
  rw [value]
  refine gather (a := a) (es := (r 8, last) :: rest) (j := 10) (n := rest.length + 1)
    (t := BitVec.ofNat 64 x.time.toNat) host stack rfl (by decide) (fun u g heap frame => ?_) ?_
    site.branch ?_ ?_
  · exact compare host site (by rw [List.length_cons]; omega) (slots_stamp _ rfl) frame
  · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
        ?_, fun j le lt => by omega, ?_, ?_⟩
    case refine_21 =>
      x_fact
      exact congrArg (r 4 + ·) (by decide)
    all_goals x_fact
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
