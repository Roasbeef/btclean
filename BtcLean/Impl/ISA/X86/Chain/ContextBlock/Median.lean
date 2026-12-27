import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Gathering
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Waiting
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.SortBlockTimes

/-!
  # The median time in ContextualCheckBlock of Core on x86-64

  The compiler inlined `CBlockIndex::GetMedianTimePast`. The sort is a function of its own.

  Checked claims:
  * `median`: the cutoff for the lock times is `medianTimePast` of the previous blocks.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt EntryAt Later Since Times eighth fixed_copy
  median_slots slots slots_stamp some_rows stamp taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a n : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {b : BtcLean.Block} {P : ChainParams}
  {es rest : Branch} {post : State → Prop}

/-- The registers of a stage. -/
local macro "registers" : tactic => `(tactic| (constructor <;> x_fact))

set_option maxRecDepth 65536 in
/-- The function stores the time for the index `j`. -/
theorem gatherStep {j : Nat} {e : Word × BlockHeader} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72))
    (value : stamp es j = e.2.time.toNat) (few : j < 11)
    (frame : Gathering p H fs n r m es (j + 1) u heap)
    (chain : EntryAt (user p) e.1 e.2 rest heap) (u0 : u 0 = e.1)
    (u2 : u 2 = BitVec.ofNat 64 (10 - j))
    (full : j = 0 → ∀ u g heap, Gathering p H fs n r m es j u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 143#64, u, g, heap, fs⟩ post)
    (more : 0 < j → ∀ u g heap, Gathering p H fs n r m es j u heap → u 0 = rest.tip →
      u 2 = BitVec.ofNat 64 (11 - j) →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 138#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 112#64, u, g, heap, fs⟩ post := by
  have moved (v : Nat → Word) (mid : Memory) (stores : Changes [(r 4 - 536#64, 88)] heap mid)
      (later : Later (user p) heap mid) (regs : Regs n r v) : Stage p H fs n 0 r m v mid :=
    frame.toStage.moved (d := 0) host stackTaken stateGap (.changes stores (by
      simpa using taken_part (frame.step.owned stackTaken) (by region)))
      (by simpa using .inr (by region)) later regs
  obtain ⟨⟨saved, ⟨u3, u4, u5, u12, df⟩, _, _, _, _, _⟩, u13, u14, times⟩ := frame
  have code := saved.code
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨shown, fixed⟩ := chain.links.user
  obtain ⟨shown', fixed'⟩ := chain.fields.user
  have time := chain.time
  have previous := chain.previous
  have later : Later (user p) heap heap := .refl
  have down : BitVec.ofNat 64 (8 * (j + 1)) + 18446744073709551608#64 =
      BitVec.ofNat 64 (8 * j) := by
    clear * - few
    bv_omega
  have word : e.2.time.toBitVec.setWidth 64 = BitVec.ofNat 64 (stamp es j) := by
    rw [value]
    exact (BitVec.ofNat_toNat 64 e.2.time.toBitVec).symm
  have stored := times.push (by decide) few
  simp only [subLiteral, BitVec.add_assoc] at stored
  clear times chain saved
  have count : (BitVec.ofNat 64 (10 - j)).setWidth 32 + 1#32 = BitVec.ofNat 32 (11 - j) := by
    clear * - few
    bv_omega
  x_run code' 138 143
  simp only [down, word, count, wide_small (show 11 - j < 2 ^ 32 by omega),
    toInt_small32 (show 11 - j < 2 ^ 31 by omega)] at code later ⊢
  refine leads_branch (fun all => ?_) fun some => ?_
  · refine full (by clear * - all few; omega) _ _ _ ⟨moved _ _ (by region) later ?_, ?_, ?_, ?_⟩
    case refine_4 => simpa only [subLiteral] using stored
    all_goals clear stored full more value moved
    · registers
    all_goals x_fact
  · refine more (by clear * - some few; omega) _ _ _ ⟨moved _ _ (by region) later ?_, ?_, ?_, ?_⟩
      ?_ ?_
    case refine_4 => simpa only [subLiteral] using stored
    all_goals clear stored full more value moved
    · registers
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- The function collects the time for the index `j` and those below it. -/
theorem gather {j : Nat} {e : Word × BlockHeader} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72))
    (at_ : es.drop (10 - j) = e :: rest) (few : j < 11)
    (next : ∀ u g heap, Gathering p H fs n r m es (11 - min 11 es.length) u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 143#64, u, g, heap, fs⟩ post)
    (frame : Gathering p H fs n r m es (j + 1) u heap)
    (chain : BranchAt (user p) (e :: rest) m) (u0 : u 0 = e.1)
    (u2 : u 2 = BitVec.ofNat 64 (10 - j)) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 112#64, u, g, heap, fs⟩ post := by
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
  refine gatherStep host stack stackTaken stateGap value few frame (chain.1.frozen frame.later) u0
    u2 (fun zero u g heap frame => ?_) fun pos u g heap frame u0 u2 => ?_
  · subst zero
    rw [show min 11 es.length = 11 by omega] at next
    exact next _ _ _ frame
  · have code' := frame.saved.code .contextualCheckBlock
    x_run code' 112 143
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

/-- The times fit 32 bits. -/
private theorem stamp_small (es : Branch) (j : Nat) : stamp es j < 2 ^ 32 := by
  rw [stamp]
  cases es.headers[10 - j]? with
  | none => decide
  | some x => exact x.time.toNat_lt

set_option maxRecDepth 65536 in
/-- The function sorts the times and takes the one in the middle. -/
theorem sorted {lo : Nat} (site : Site p H P a es b r m) (host : Host p lib fs)
    (headers : Linked p CoreHeaderAMD64.image heap) (few : lo < 11)
    (perm : (slots (stamp es) lo 11).Perm
      ((es.headers.take medianTimeSpan).map fun x => x.time.toNat))
    (frame : Gathering p H fs (.ofNat 64 es.length) r m es lo u heap)
    (next : ∀ u g heap s, Stage p H fs (.ofNat 64 es.length) 0 r m u heap →
      Waiting p (medianTimePast es.headers) s b.txs.val u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 269#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 143#64, u, g, heap, fs⟩ post := by
  have small := stamp_small es
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have stage := frame.toStage
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.txs
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have rows := rows.frozen stage.later
  simp only [BitVec.add_assoc, addLiterals] at last
  have ends : start + BitVec.ofNat 64 (16 * b.txs.val.length) ≠ start := by
    obtain ⟨x, xs, txs⟩ := List.exists_cons_of_ne_nil site.some
    rw [txs] at room ⊢
    exact some_rows (by decide) room
  clear site
  obtain ⟨⟨saved, regs, _, _, _, _, _⟩, u13, u14, times⟩ := frame
  have ⟨u3, u4, u5, u12, df⟩ := regs
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code := saved.code
  have code' := code .contextualCheckBlock
  have other : r 4 - 536#64 + BitVec.ofNat 64 (8 * lo) ≠ r 4 - 448#64 := by
    clear * - few
    bv_omega
  simp only [subLiteral, BitVec.add_assoc] at other
  have old : Later (user p) heap heap := .refl
  x_run code'
  refine leads_branch (fun same => absurd same other) fun _ => ?_
  x_run code'
  x_call leads_sortBlockTimes host headers (b := r 4 - 536#64) (lo := lo) (w := stamp es)
    (space := ⟨by simp only [↓readPut]; region, by simp only [↓readPut]; region, by region,
      by simp only [↓readPut]; region⟩)
    (times := times.keep (rs := [(r 4 - 816#64, 8)]) (by region) fun j le lt => clear_cons (by
      clear * - lt
      region) clear_nil)
    (r7 := by simp only [↓readPut, subLiteral, BitVec.add_assoc])
    (r6 := by
      simp only [↓readPut, subLiteral, BitVec.add_assoc]
      rfl) with q out changes' ⟨w, times', sorted, perm'⟩
  have value : w (lo + (11 - lo) / 2) = medianTimePast es.headers :=
    median_slots sorted (perm'.trans perm) few
  have word := times' (lo + (11 - lo) / 2) (Nat.le_add_right _ _) (by omega)
  have regs' : Regs (.ofNat 64 es.length) r q := by registers
  have now : Stage p H fs (.ofNat 64 es.length) 0 r m q out :=
    stage.moved host stackTaken stateGap (d := 0) (S := [(r 4 - 536#64, 88),
      (r 4 - 17544#64, 16744)]) (.changes (by region) (by
        have taken := stage.step.owned stackTaken
        simpa using ⟨taken_part taken (by region), taken_part taken (by region)⟩))
      (by simpa using ⟨.inr (by region), .inl (by region)⟩) old regs'
  clear changes' saved regs regs' stage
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
  generalize lo + (11 - lo) / 2 = k at value word place few'
  clear times times' sorted perm perm' small
  have cells := fixed_copy now.later fixed
  have first' : readLE out (r 7 + 80#64) 8 = start := by x_fact
  have last' : readLE out (r 7 + 88#64) 8 = start + BitVec.ofNat 64 (16 * b.txs.val.length) := by
    x_fact
  clear cells first last
  x_run code' 269
  rotate_left
  · rw [size, amount, half, place]
    region
  simp only [size, amount, half, place, word]
  refine leads_branch (fun yes => absurd yes ends) fun _ => ?_
  refine next _ _ out start { now with
      regs := now.regs.keep (l := [3, 4, 5, 12, 48]) ?_ (by decide) } ⟨?_, ?_, ?_, room, rows⟩
  · x_keeps
  · x_fact
  · x_fact
    rw [value]
  · x_fact

/-- The cutoff for the lock times is the median time of the previous blocks. -/
theorem median (site : Site p H P a rest b r m) (host : Host p lib fs)
    (headers : Linked p CoreHeaderAMD64.image m)
    (stage : Stage p H fs (.ofNat 64 rest.length) 0 r m u heap) (some : rest ≠ [])
    (u0 : u 0 = r 1) (u2 : u 2 = 0#64) (u13 : u 13 = r 4 - 448#64) (u14 : u 14 = r 4 - 448#64)
    (next : ∀ u g heap s, Stage p H fs (.ofNat 64 rest.length) 0 r m u heap →
      Waiting p (medianTimePast rest.headers) s b.txs.val u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 269#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 112#64, u, g, heap, fs⟩ post := by
  obtain ⟨e, es, whole⟩ := List.exists_cons_of_ne_nil some
  refine gather (rest := es) (es := rest) (j := 10) (e := e) host site.stack site.stackTaken
    site.stateGap (by rw [Nat.sub_self, List.drop_zero, whole]) (by decide)
    (fun u g heap frame => ?_) ⟨stage, ?_, u14, fun j le lt => by omega⟩ (whole ▸ site.branch) ?_ u2
  · exact sorted site host (headers.frozen frame.later) (by rw [whole, List.length_cons]; omega)
      (slots_stamp _ rfl) frame next
  · rw [u13]
    bv_omega
  · rw [u0, site.tip, whole]
    rfl

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
