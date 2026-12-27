import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Cover
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Gathering
import BtcLean.Impl.ISA.RV64.Chain.SortBlockTimes

/-!
  # The check of the median time in Core on RV64

  The compiler inlined `CBlockIndex::GetMedianTimePast` into
  `ContextualCheckBlockHeader`. The sort is a function of its own.

  Checked claims:
  * `leads_median`: the function goes on exactly if the time of the header is
    after the median time of the previous blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {cell a t : Word} {x last : BlockHeader} {rest es : Branch} {m heap : Memory}
  {r u : Nat → Word} {shows : Nat → Prop} {n : Nat}

set_option maxRecDepth 65536 in
/-- The function stores the time for the index `j`. -/
private theorem step {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (stack : Owned p.readable p.writable 16 (r 2 - 17248#64, 17248))
    (value : stamp es j = e.2.time.toNat) (few : j < 11) {u : Nat → Word} {heap : Memory}
    (frame : Gathering p lib cell a n r m t es (j + 1) u heap) (chain : EntryAt p e.1 e.2 rest m)
    (u15 : u 15 = e.1)
    (full : j = 0 → ∀ u heap, Gathering p lib cell a n r m t es j u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 156#64, u, heap⟩ post)
    (more : 0 < j → ∀ u heap, Gathering p lib cell a n r m t es j u heap → u 15 = rest.tip →
      Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 138#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 142#64, u, heap⟩ post := by
  obtain ⟨⟨⟨host, code, u2, u23, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩, u9,
    u18, u19, u21, u24, height⟩, u8, u20, u22, u25, times, changes, later⟩ := frame
  have code' := code.header .contextualCheckBlockHeader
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
  rv_run code' 138 156
  simp only [down, word] at host code later ⊢
  refine leads_branch (fun start => ?_) fun other => ?_
  · refine full (by clear * - start few; bv_omega) _ _ ?_
    clear start full more value
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, later⟩
    case refine_12 => simpa only [subLiteral] using stored
    all_goals clear stored
    · constructor <;> rv_fact
    all_goals rv_fact
  · refine more (Nat.pos_of_ne_zero ?_) _ _ ?_ ?_
    · rintro rfl
      exact other (by simp)
    · clear other full more value
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, later⟩
      case refine_12 => simpa only [subLiteral] using stored
      all_goals clear stored
      · constructor <;> rv_fact
      all_goals rv_fact
    · rv_fact

set_option maxRecDepth 65536 in
/-- The function collects the time for the index `j` and those below it. -/
private theorem gather {post : State → Prop} {j : Nat} {e : Word × BlockHeader} {rest : Branch}
    (stack : Owned p.readable p.writable 16 (r 2 - 17248#64, 17248))
    (at_ : es.drop (10 - j) = e :: rest) (few : j < 11)
    (next : ∀ u heap, Gathering p lib cell a n r m t es (11 - min 11 es.length) u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 156#64, u, heap⟩ post)
    {u : Nat → Word} {heap : Memory} (frame : Gathering p lib cell a n r m t es (j + 1) u heap)
    (chain : BranchAt p (e :: rest) m) (u15 : u 15 = e.1) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 142#64, u, heap⟩ post := by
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
  refine step stack value few frame chain.1 u15 (fun zero u heap frame => ?_)
    fun pos u heap frame u15 => ?_
  · subst zero
    rw [show min 11 es.length = 11 by omega] at next
    exact next u heap frame
  · have host := frame.host
    have code' := frame.code.header .contextualCheckBlockHeader
    rv_run code' 142 604
    cases rest with
    | nil =>
      rw [List.length_nil] at size
      rw [show 11 - min 11 es.length = j by omega] at next
      rw [Branch.tip, ite_eq_left rfl]
      have u8 := frame.u8
      have u22 := frame.u22
      have other : r 2 - 568#64 + BitVec.ofNat 64 (8 * j) ≠ r 2 - 480#64 := by
        clear * - few
        bv_omega
      simp only [subLiteral, BitVec.add_assoc] at other
      rv_run code' 156 164
      rw [ite_eq_right other]
      rv_run code' 156
      exact next u heap frame
    | cons f rest =>
      have live := host.live (a := f.1) (by have := chain.2.1.links.shown; region)
      rw [Branch.tip, ite_eq_right live]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      refine ih i (Nat.lt_succ_self i) ?_ (by omega) frame chain.2 u15
      rw [show 10 - i = 10 - (i + 1) + 1 by omega, ← List.drop_drop, at_]
      rfl

/-- The offset of the element in the middle. -/
private theorem middle : ∀ lo < 11, (BitVec.ofNat 64 (8 * (11 - lo)) >>> 63 +
    BitVec.ofNat 64 (11 - lo)).sshiftRight 1 <<< 3 = BitVec.ofNat 64 (8 * ((11 - lo) / 2)) := by
  decide

set_option maxRecDepth 65536 in
/-- The function sorts the times and compares the one in the middle with the time of
the header. -/
private theorem compare {lo : Nat} (moves : lib.Covers (moveLibrary p))
    (site : Site p H P a x last rest r m) (few : lo < 11)
    (perm : (slots (stamp es) lo 11).Perm
      ((es.headers.take medianTimeSpan).map fun x => x.time.toNat))
    (frame : Gathering p lib cell a (rest.length + 1) r m (BitVec.ofNat 64 x.time.toNat) es lo u
      heap) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 156#64, u, heap⟩ fun t =>
      medianTimePast es.headers < x.time.toNat ∧
          Midway p lib H P cell a x last rest r m 188#64 t ∧ t.regs 22 = r 2 - 480#64 ∨
        ¬medianTimePast es.headers < x.time.toNat ∧
          Midway p lib H P cell a x last rest r m 1172#64 t ∧ t.regs 22 = r 2 - 480#64 := by
  have small : ∀ j, stamp es j < 2 ^ 32 := by
    intro j
    rw [stamp]
    cases es.headers[10 - j]? with
    | none => decide
    | some x => exact x.time.toNat_lt
  have stack := site.stack
  obtain ⟨⟨⟨host, code, u2, u23, kept, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg⟩, u9,
    u18, u19, u21, u24, height⟩, u8, u20, u22, u25, times, changes, later⟩ := frame
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have keep := host.keep
  have code' := code.header .contextualCheckBlockHeader
  rv_run code'
  rv_call leads_sortBlockTimes host code.header moves (b := r 2 - 568#64) (lo := lo)
    (w := stamp es) (space := ⟨by simp only [↓readPut]; region, by region,
      by simp only [↓readPut]; region⟩)
    with q out changes' ⟨w, times', sorted, perm'⟩
  have value : w (lo + (11 - lo) / 2) = medianTimePast es.headers :=
    median_slots sorted (perm'.trans perm) few
  have fits : w (lo + (11 - lo) / 2) < 2 ^ 32 := by
    have mem : w (lo + (11 - lo) / 2) ∈ slots w lo 11 :=
      List.mem_map.mpr ⟨_, List.mem_range'_1.mpr (by omega), rfl⟩
    obtain ⟨j, _, eq⟩ := List.mem_map.mp (perm'.subset mem)
    exact eq ▸ small j
  have word := times' (lo + (11 - lo) / 2) (Nat.le_add_right _ _) (by omega)
  have size : r 2 + 18446744073709551136#64 -
      (r 2 + (18446744073709551048#64 + BitVec.ofNat 64 (8 * lo))) =
        BitVec.ofNat 64 (8 * (11 - lo)) := by
    clear * - few
    bv_omega
  have amount := eighth (n := 11 - lo) (by omega)
  have half := middle lo few
  have place : r 2 + (18446744073709551048#64 + (BitVec.ofNat 64 (8 * lo) +
      BitVec.ofNat 64 (8 * ((11 - lo) / 2)))) =
        r 2 - 568#64 + BitVec.ofNat 64 (8 * (lo + (11 - lo) / 2)) := by
    rw [Nat.mul_add, BitVec.ofNat_add]
    simp only [subLiteral, BitVec.add_assoc]
  have few' : lo + (11 - lo) / 2 < 11 := by omega
  generalize lo + (11 - lo) / 2 = k at value fits word place few'
  clear times times' sorted perm perm' small
  have code' := code.header .contextualCheckBlockHeader
  rv_run code' 182
  simp only [size, amount, half, place]
  rv_run code' 188 1172
  clear word size amount half place
  have changed : Changes [(r 2 - 17248#64, 17248)] m out := by region
  have site := site.since (.changes changed (by simpa using site.stackTaken)) later
  have busy : Busy p lib cell a (rest.length + 1) r q out := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> rv_fact
    all_goals rv_fact
  have last22 : q 22 = r 2 - 480#64 := by rv_fact
  have whole := x.time.toNat_lt
  rw [toInt_small (by omega), toInt_small (by omega), value]
  refine leads_branch (fun late => ?_) fun fine => ?_
  · exact .done (.inr ⟨by omega, ⟨rfl, busy.keeps (by dsimp only; rv_keeps), site, changed, later⟩,
      by rv_fact⟩)
  · exact .done (.inl ⟨by omega, ⟨rfl, busy.keeps (by dsimp only; rv_keeps), site, changed, later⟩,
      by rv_fact⟩)

set_option maxRecDepth 65536 in
/-- The second check. -/
theorem leads_median (moves : lib.Covers (moveLibrary p)) (site : Site p H P a x last rest r m)
    (busy : Busy p lib cell a (rest.length + 1) r u heap)
    (changed : Changes [(r 2 - 17248#64, 17248)] m heap) (later : Later p m heap) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 120#64, u, heap⟩ fun t =>
      medianTimePast (last :: rest.headers) < x.time.toNat ∧
          Midway p lib H P cell a x last rest r m 188#64 t ∧ t.regs 22 = r 2 - 480#64 ∨
        ¬medianTimePast (last :: rest.headers) < x.time.toNat ∧
          Midway p lib H P cell a x last rest r m 1172#64 t ∧ t.regs 22 = r 2 - 480#64 := by
  have stack := site.stack
  have ⟨⟨shown, fixed⟩, _, _, _, time, _, _⟩ := site.header
  have value : x.time.toBitVec.setWidth 64 = BitVec.ofNat 64 x.time.toNat :=
    (BitVec.ofNat_toNat 64 x.time.toBitVec).symm
  have frame := busy
  obtain ⟨⟨host, code, u2, u23, kept, _⟩, u9, u18, u19, u21, u24, height⟩ := busy
  have code' := code.header .contextualCheckBlockHeader
  rv_run code' 142
  rw [value]
  refine gather (cell := cell) (a := a) (es := (r 14, last) :: rest) (j := 10)
    (n := rest.length + 1) (t := BitVec.ofNat 64 x.time.toNat) stack rfl (by decide)
    (fun u heap frame => ?_) ?_ site.branch ?_
  · exact compare moves site (by rw [List.length_cons]; omega) (slots_stamp _ rfl) frame
  · refine ⟨frame.keeps (by rv_keeps), ?_, ?_, ?_, ?_, ?_, changed, later⟩
    case refine_5 => intro j le lt; omega
    case refine_1 =>
      simp only [↓readPut, subLiteral, BitVec.add_assoc]
      exact congrArg (r 2 + ·) (by decide)
    all_goals rv_fact
  · rv_fact

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
