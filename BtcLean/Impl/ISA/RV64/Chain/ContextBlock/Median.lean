import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Gathering
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Waiting
import BtcLean.Impl.ISA.RV64.Chain.SortBlockTimes

/-!
  # The median time in ContextualCheckBlock of Core on RV64

  The compiler inlined `CBlockIndex::GetMedianTimePast` into `ContextualCheckBlock`. The sort
  is a function of its own.

  Checked claims:
  * `median`: the cutoff is the median time of the previous blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell a n : Word} {b : BtcLean.Block} {P : ChainParams} {es rest : Branch}
  {post : State → Prop}

/-- The registers of a stage. -/
local macro "registers" : tactic => `(tactic|
  (constructor
   case kept => rv_keeps
   all_goals rv_fact))

set_option maxRecDepth 65536 in
/-- The function stores the time for the index `j`. -/
theorem gatherStep {j : Nat} {e : Word × BlockHeader}
    (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72))
    (value : stamp es j = e.2.time.toNat) (few : j < 11)
    (frame : Gathering p lib H cell n r m es (j + 1) u heap) (chain : EntryAt p e.1 e.2 rest heap)
    (u15 : u 15 = e.1)
    (full : j = 0 → ∀ u heap, Gathering p lib H cell n r m es j u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 138#64, u, heap⟩ post)
    (more : 0 < j → ∀ u heap, Gathering p lib H cell n r m es j u heap → u 15 = rest.tip →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 118#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 122#64, u, heap⟩ post := by
  have store (S : List (Word × Nat)) (mid : Memory) := frame.toStage.store (S := S) (mid := mid)
    stackTaken stateGap
  obtain ⟨⟨⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩,
    ⟨u2, u8, u9, u18, u19, u20, u21, kept⟩, later, _, _⟩, u13, u23, u24, times⟩ := frame
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  obtain ⟨shown, fixed⟩ := chain.links
  obtain ⟨shown', fixed'⟩ := chain.fields
  have time := chain.time
  have previous := chain.previous
  have old : Later p heap heap := .refl
  have down : BitVec.ofNat 64 (8 * (j + 1)) + 18446744073709551608#64 =
      BitVec.ofNat 64 (8 * j) := by
    clear * - few
    bv_omega
  have word : e.2.time.toBitVec.setWidth 64 = BitVec.ofNat 64 (stamp es j) := by
    rw [value]
    exact (BitVec.ofNat_toNat 64 e.2.time.toBitVec).symm
  have stored := times.push (by decide) few
  simp only [subLiteral, BitVec.add_assoc] at stored
  clear times chain
  rv_run code' 118 138
  simp only [down, word] at host code later ⊢
  have both (mid : Memory) (stores : Changes [(r 2 - 17488#64, 17488)] heap mid) :=
    store _ mid stores (by simpa using .refl)
  refine leads_branch (fun start => ?_) fun other => ?_
  · refine full (by clear * - start few; bv_omega) _ _ ?_
    clear start full more value store
    refine ⟨⟨?_, ?_, later, (both _ (by region)).1, (both _ (by region)).2⟩, ?_, ?_, ?_, ?_⟩
    case refine_6 => simpa only [subLiteral] using stored
    all_goals clear stored
    · constructor <;> rv_fact
    · registers
    all_goals rv_fact
  · refine more (Nat.pos_of_ne_zero ?_) _ _ ?_ ?_
    · rintro rfl
      exact other (by simp)
    · clear other full more value store
      refine ⟨⟨?_, ?_, later, (both _ (by region)).1, (both _ (by region)).2⟩,
        ?_, ?_, ?_, ?_⟩
      case refine_6 => simpa only [subLiteral] using stored
      all_goals clear stored
      · constructor <;> rv_fact
      · registers
      all_goals rv_fact
    · rv_fact

set_option maxRecDepth 65536 in
/-- The function collects the time for the index `j` and those below it. -/
theorem gather {j : Nat} {e : Word × BlockHeader}
    (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72))
    (at_ : es.drop (10 - j) = e :: rest) (few : j < 11)
    (next : ∀ u heap, Gathering p lib H cell n r m es (11 - min 11 es.length) u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 138#64, u, heap⟩ post)
    (frame : Gathering p lib H cell n r m es (j + 1) u heap)
    (chain : BranchAt p (e :: rest) m) (u15 : u 15 = e.1) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 122#64, u, heap⟩ post := by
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
  refine gatherStep stack stackTaken stateGap value few frame (chain.1.frozen frame.later) u15
    (fun zero u heap frame => ?_) fun pos u heap frame u15 => ?_
  · subst zero
    rw [show min 11 es.length = 11 by omega] at next
    exact next u heap frame
  · have host := frame.saved.host
    have code' := frame.saved.code .contextualCheckBlock
    rv_run code' 122 1044
    cases rest with
    | nil =>
      rw [List.length_nil] at size
      rw [show 11 - min 11 es.length = j by omega] at next
      rw [Branch.tip, ite_eq_left rfl]
      have u23 := frame.u23
      have u24 := frame.u24
      have other : r 2 - 592#64 + BitVec.ofNat 64 (8 * j) ≠ r 2 - 504#64 := by
        clear * - few
        bv_omega
      simp only [subLiteral, BitVec.add_assoc] at other
      rv_run code' 138 146
      rw [ite_eq_right other]
      rv_run code' 138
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

/-- The times fit 32 bits. -/
private theorem stamp_small (es : Branch) (j : Nat) : stamp es j < 2 ^ 32 := by
  rw [stamp]
  cases es.headers[10 - j]? with
  | none => decide
  | some x => exact x.time.toNat_lt

set_option maxRecDepth 65536 in
/-- The function sorts the times and takes the one in the middle. -/
theorem sorted {lo : Nat} (site : Site p H P a es b r m) (moves : lib.Covers (moveLibrary p))
    (headers : Linked p CoreHeaderRV64.image heap) (few : lo < 11)
    (perm : (slots (stamp es) lo 11).Perm
      ((es.headers.take medianTimeSpan).map fun x => x.time.toNat))
    (frame : Gathering p lib H cell (.ofNat 64 es.length) r m es lo u heap)
    (next : ∀ u heap s, Stage p lib H cell (.ofNat 64 es.length) 0 r m u heap →
      Waiting p (medianTimePast es.headers) s b.txs.val u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 216#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 138#64, u, heap⟩ post := by
  have small := stamp_small es
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have stage := frame.toStage
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.txs
  have rows := rows.frozen stage.later
  simp only [BitVec.add_assoc, addLiterals] at last
  have ends : start + BitVec.ofNat 64 (16 * b.txs.val.length) ≠ start := by
    obtain ⟨x, xs, txs⟩ := List.exists_cons_of_ne_nil site.some
    rw [txs] at room ⊢
    exact some_rows (by decide) room
  clear site
  obtain ⟨⟨saved, regs, _, _, _⟩, u13, u23, u24, times⟩ := frame
  have ⟨u2, u8, u9, u18, u19, u20, u21, kept⟩ := regs
  have host := saved.host
  have code := saved.code
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have keep := host.keep
  have code' := code .contextualCheckBlock
  have old : Later p heap heap := .refl
  rv_run code'
  rv_call leads_sortBlockTimes host headers moves (b := r 2 - 592#64) (lo := lo)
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
  have regs' : Regs cell (.ofNat 64 es.length) r q := by registers
  have now : Stage p lib H cell (.ofNat 64 es.length) 0 r m q out :=
    stage.moved stackTaken stateGap (d := 0) (.changes changes' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      have taken := stage.step.owned stackTaken
      exact ⟨taken_part taken (by region), taken_part taken (by region)⟩))
      (by simpa using ⟨by region, by region⟩) old host code regs'
  clear changes' saved regs regs' stage
  have size : r 2 + 18446744073709551112#64 -
      (r 2 + (18446744073709551024#64 + BitVec.ofNat 64 (8 * lo))) =
        BitVec.ofNat 64 (8 * (11 - lo)) := by
    clear * - few
    bv_omega
  have amount := eighth (n := 11 - lo) (by omega)
  have half := middle lo few
  have place : r 2 + (18446744073709551024#64 + (BitVec.ofNat 64 (8 * lo) +
      BitVec.ofNat 64 (8 * ((11 - lo) / 2)))) =
        r 2 - 592#64 + BitVec.ofNat 64 (8 * (lo + (11 - lo) / 2)) := by
    rw [Nat.mul_add, BitVec.ofNat_add]
    simp only [subLiteral, BitVec.add_assoc]
  have few' : lo + (11 - lo) / 2 < 11 := by omega
  generalize lo + (11 - lo) / 2 = k at value fits word place few'
  clear times times' sorted perm perm' small
  have cells := fixed_copy now.later fixed
  have first' : readLE out (r 10 + 80#64) 8 = start := by rv_fact
  have last' : readLE out (r 10 + 88#64) 8 = start + BitVec.ofNat 64 (16 * b.txs.val.length) := by
    rv_fact
  clear cells first last
  have code' := code .contextualCheckBlock
  rv_run code' 174
  simp only [size, amount, half, place]
  rv_run code' 216
  refine leads_branch (fun yes => absurd yes ends) fun _ => ?_
  refine next _ out start
    { now with regs := now.regs.keep (l := [2, 8, 9, 18, 19, 20, 21, 3, 4]) ?_ (by decide) }
    ⟨?_, ?_, ?_, room, rows⟩
  · rv_keeps
  · rv_fact
  · rv_fact
    rw [value]
  · rv_fact

/-- The cutoff for the lock times is the median time of the previous blocks. -/
theorem median (site : Site p H P a rest b r m) (moves : lib.Covers (moveLibrary p))
    (headers : Linked p CoreHeaderRV64.image m)
    (stage : Stage p lib H cell (.ofNat 64 rest.length) 0 r m u heap)
    (some : rest ≠ []) (u15 : u 15 = r 13) (u13 : u 13 = r 2 - 592#64)
    (u23 : u 23 = r 2 - 504#64) (u24 : u 24 = r 2 - 504#64)
    (next : ∀ u heap s, Stage p lib H cell (.ofNat 64 rest.length) 0 r m u heap →
      Waiting p (medianTimePast rest.headers) s b.txs.val u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 216#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 122#64, u, heap⟩ post := by
  obtain ⟨e, es, whole⟩ := List.exists_cons_of_ne_nil some
  refine gather (rest := es) (es := rest) (j := 10) (e := e) site.stack site.stackTaken
    site.stateGap (by rw [Nat.sub_self, List.drop_zero, whole]) (by decide) (fun u heap frame => ?_)
    ⟨stage, u13, ?_, u24, fun j le lt => by omega⟩ (whole ▸ site.branch) ?_
  · exact sorted site moves (headers.frozen frame.later) (by rw [whole, List.length_cons]; omega)
      (slots_stamp _ rfl) frame next
  · rw [u23]
    bv_omega
  · rw [u15, site.tip, whole]
    rfl

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
