import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Marked
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Marking
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Outside
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Regs
import BtcLean.Impl.ISA.RV64.Chain.EntryInsert

/-!
  # The entries above a failed block in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `Site.marked_gap`: the index with another set of changed entries is apart from the stack.
  * `mark_entry`: the function changes the status of one entry, but not the flag for a failed
    block, and adds the entry to the set of changed entries.
  * `mark_entries`: it does this for each entry above the failed block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x x' : BlockHeader} {rest : Branch}
  {cell a c w y log : Word} {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word}
  {m heap : Memory} {shows : Nat → Prop}

/-- The index with another set of changed entries is apart from the other places. Each new node
was not in use at the start. -/
theorem Site.marked_gap (site : Site p p lib H P genesis I x cell a c cost r m) {t : Shape}
    {key : Word → Word} (origin : ∀ s ∈ setParts (c + 2176#64) t.list,
      s ∈ setParts (c + 2176#64) I.changed.list ∨ Unused H m s) :
    ∀ q ∈ (I.withChanged t key).parts c, Apart (stackOf r) q ∧ Apart (r 12, 72) q ∧
      (r 13 ≠ 0#64 → Apart (r 13, 8) q) := by
  intro q mem
  have which : q ∈ I.parts c ∨ q ∈ setParts (c + 2176#64) t.list := by
    simp only [HeaderIndex.parts, HeaderIndex.tables_eq, HeaderIndex.failures, List.mem_cons,
      List.mem_append] at mem ⊢
    rcases mem with mem | (mem | mem | mem) | mem
    · exact .inl (.inl mem)
    · exact .inl (.inr (.inl (.inl mem)))
    · exact .inl (.inr (.inl (.inr (.inl mem))))
    · exact .inr mem
    · exact .inl (.inr (.inr mem))
  rcases which with old | mem
  · exact site.indexGap q old
  · rcases origin q mem with old | new
    · exact site.indexGap q (I.changed_part old)
    · exact ⟨(new.apart site.stackTaken).symm, (new.apart site.state.taken).symm,
        fun some => (new.apart (site.place some).2.1).symm⟩

/-- The function sets the flag 64 in the lower half of a word. The flag 32 stays the same. -/
private theorem keeps_flag (v : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 32 v) |||
      64#64)) &&& 32#64 = v &&& 32#64 := by
  have low (v : Word) : BitVec.setWidth 64 (BitVec.setWidth 32 v) &&& 32#64 = v &&& 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    by_cases five : i = 5
    · subst five
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      simp
    · have : (32 % 2 ^ 64).testBit i = false := by
        rw [show 32 % 2 ^ 64 = 2 ^ 5 by decide, Nat.testBit_two_pow]
        simpa using Ne.symm five
      rw [this, Bool.and_false, Bool.and_false]
  rw [low, BitVec.and_or_distrib_right, show 32#64 = BitVec.ofNat 64 32 from rfl,
    status_flags v (f := 32) (by decide)]
  simp

set_option maxRecDepth 65536 in
/-- The function marks one entry. -/
theorem mark_entry (marked : Marked p lib H cell c I x R d r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : IndexCover p lib H)
    (all : stackOf r ∈ R) (marks : ∀ q ∈ markParts I c, q ∈ R) (few : d + 1 ≤ cost)
    (regs : Marking cell c w r u) (u20 : u 20 = y + 40#64) (mem : y ∈ I.nodes)
    (place : readLE heap (r 2 - 528#64) 8 = y + 40#64) (entry : EntryAt p (y + 40#64) x' rest m) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1112#64, u, heap⟩ fun s =>
      s.pc = (if rest.tip = w then coreRV64AcceptBlockHeaderBase + 1146#64 else
        coreRV64AcceptBlockHeaderBase + 1112#64) ∧ Marking cell c w r s.regs ∧
          s.regs 20 = rest.tip ∧ readLE s.mem (r 2 - 528#64) 8 = rest.tip ∧
            Marked p lib H cell c I x R (d + 1) r m s.mem := by
  obtain ⟨now, ⟨t, key, index, origin⟩, fresh⟩ := marked
  have ⟨u2, u8, u9, u18, u19, u24, u25, u27, kept⟩ := regs
  have stack := site.stack
  have own := index.status y mem
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code' 1128
  refine leads_pause (known := fun e => Changes [(y + 128#64, 4)] heap e ∧
    readLE e (y + 128#64) 4 = BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.signExtend 64 (BitVec.setWidth 32 (readLE heap (y + 128#64) 4)) ||| 64#64)))
    ⟨by region, by rv_fact; rw [BitVec.ushiftRight_zero]⟩ ?_
  rintro e ⟨stores, value⟩
  have keep : readLE heap (y + 128#64) 4 &&& 32#64 ≠ 0#64 →
      readLE e (y + 128#64) 4 &&& 32#64 ≠ 0#64 := by
    rw [value, keeps_flag]
    exact id
  obtain ⟨step, same, index⟩ := index.flagged mem stores now.frame.host.null keep
  have inside : (y + 128#64, 4) ∈ R := marks _ (List.mem_append_left _
    (List.mem_map.mpr ⟨y, mem, rfl⟩))
  have part : (y, 200) ∈ I.parts c := I.table_part (by simp [tableParts, mem])
  have ⟨stackGap, stateGap, _⟩ := site.indexGap _ part
  have shown := (site.index.table.nodes y mem).shown
  have inner : Part (y + 128#64, 4) (y, 200) := by region
  have now1 := now.other site step same (List.forall_mem_singleton.mpr (.inl ⟨_, inside, .refl⟩))
    (List.forall_mem_singleton.mpr (.inr (stackGap.mono_right inner)))
  have fresh1 := now1.fresh site fresh (step.copy fresh.taken (List.forall_mem_singleton.mpr
    ((stateGap.mono_right inner).symm)))
  have place1 : readLE e (r 2 - 528#64) 8 = y + 40#64 := by
    have : Copy heap e (r 2 - 528#64) (r 2 - 528#64) 8 := changes_copy stores
      (List.forall_mem_singleton.mpr ((stackGap.mono (by region)).mono_right inner).symm)
    rv_fact
  have code' := now1.frame.code.index .acceptBlockHeader
  rv_run code'
  have low : r 2 - 544#64 - 4272#64 = r 2 - 4816#64 := by
    rw [BitVec.sub_sub]
    rfl
  have area : Part (r 2 - 4816#64, 4272) (stackOf r) := by region
  have taken := now1.texts.step.owned site.stackTaken
  have clear := site.marked_gap (key := key) origin
  have setGap (q : Word × Nat) (mem : q ∈ setParts (c + 2176#64) t.list) :
      q ∈ (I.withChanged t key).parts c := (I.withChanged t key).changed_part mem
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, hold, bytes, null⟩ := now1.frame.host
  rv_heap (leads_entryInsert (H := H) (h := c + 2176#64) (t := t) (key := key) (k := y + 40#64)
    now1.frame.host now1.frame.code.index (by
      constructor <;> try simp only [↓readPut]
      case cover => exact cover
      case link => decide
      case stack => rw [low]; region
      case stackTaken => rw [low]; exact taken_part taken area
      case set => exact index.changed
      case gap => rw [low]; exact fun q mem => (clear q (setGap q mem)).1.mono area
      case r10 => rw [BitVec.add_assoc]; rfl
      case shown => region
      case taken => exact taken_part taken (by region)
      case away => rw [low]; region
      case value => rv_fact
      case room => exact now1.room site 1 (by omega))) with q out same2 keeps2 ⟨joined, step2⟩
  simp only [setInsertParts, ↓readPut, low] at step2
  obtain ⟨t', key', index, origin'⟩ := index.joined joined step2 same2 null fun q mem =>
    (clear q mem).1.mono area
  have now2 := now1.other site step2 same2 (List.forall_mem_cons.mpr ⟨.inl ⟨_, all, area⟩,
    fun q mem => (origin q mem).imp_left fun old => ⟨q, marks q (List.mem_append_right _ old),
      .refl⟩⟩) (List.forall_mem_cons.mpr ⟨.inl (by region), fun q mem =>
      .inr (clear q (setGap q mem)).1⟩)
  have fresh2 := now2.fresh site fresh1 (step2.copy fresh1.taken (List.forall_mem_cons.mpr
    ⟨site.stateGap.mono area, fun q mem => (clear q (setGap q mem)).2.1.symm⟩))
  have entry := entry.frozen now2.same
  have ⟨links, linksFixed⟩ := entry.links
  have previous := entry.previous
  have code' := now2.frame.code.index .acceptBlockHeader
  rv_run code' 1112 1146
  refine leads_pause (known := fun e => Changes [spare r] out e ∧
    readLE e (r 2 - 528#64) 8 = rest.tip) ⟨by region, by rv_fact⟩ ?_
  rintro last ⟨stores3, place3⟩
  have origin2 (q : Word × Nat) (mem : q ∈ setParts (c + 2176#64) t'.list) :
      q ∈ setParts (c + 2176#64) I.changed.list ∨ Unused H m q :=
    (origin' q mem).elim (origin q) fun new => .inr (new.since now1.texts.step)
  have spares : Part (spare r) (stackOf r) := by region
  obtain ⟨same3, now3, stay⟩ := now2.args site all stores3
  refine .done ⟨rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, by rv_fact, place3, now3,
    ⟨t', key', ?_, origin2⟩, now3.fresh site fresh2 stay⟩
  refine index.since (.changes stores3 (List.forall_mem_singleton.mpr
    (taken_part (now2.texts.step.owned site.stackTaken) spares))) same3 null
      (List.forall_mem_singleton.mpr fun q mem => ?_)
  exact (site.marked_gap (key := key') origin2 q mem).1.mono spares

/-- The function marks the entries of a branch until it reaches the failed entry. -/
theorem mark_entries (site : Site p p lib H P genesis I x cell a c cost r m)
    (cover : IndexCover p lib H) (all : stackOf r ∈ R) (marks : ∀ q ∈ markParts I c, q ∈ R)
    (es : Branch) (chain : BranchAt p es m) (inside : ∀ e ∈ es, ∃ y ∈ I.nodes, e.1 = y + 40#64)
    (failed : w ∈ es.map Prod.fst) (above : es.tip ≠ w) (few : d + es.length ≤ cost)
    (marked : Marked p lib H cell c I x R d r m heap) (regs : Marking cell c w r u)
    (u20 : u 20 = es.tip) (place : readLE heap (r 2 - 528#64) 8 = es.tip) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 1112#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 1146#64) fun v out =>
        Marking cell c w r v ∧ Marked p lib H cell c I x R (d + es.length) r m out) := by
  induction es generalizing d u heap with
  | nil => simp at failed
  | cons e rest ih =>
    obtain ⟨y, mem, eq⟩ := inside e (.head _)
    obtain ⟨b, x'⟩ := e
    obtain rfl : b = y + 40#64 := eq
    rw [List.length_cons] at few ⊢
    refine (mark_entry marked site cover all marks (by omega) regs u20 mem place chain.1).bind ?_
    rintro ⟨_, v, out⟩ ⟨at_, regs, v20, place, marked⟩
    dsimp only at at_ regs v20 place marked
    subst at_
    by_cases last : Branch.tip rest = w
    · rw [ite_eq_left last]
      exact .done ⟨rfl, regs, marked.less (by omega)⟩
    · rw [ite_eq_right last]
      have failed : w ∈ rest.map Prod.fst := by
        rcases List.mem_cons.mp failed with same | mem
        · exact absurd same.symm above
        · exact mem
      refine (ih chain.2 (fun e mem => inside e (.tail _ mem)) failed last (by omega) marked regs
        v20 place).mono ?_
      rintro s ⟨at_, regs, marked⟩
      exact ⟨at_, regs, marked.less (by omega)⟩

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
