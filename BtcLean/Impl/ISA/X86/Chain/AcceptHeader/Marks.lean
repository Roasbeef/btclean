import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Calls
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Marked
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Marking
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Outside
import BtcLean.Impl.ISA.X86.Chain.EntryInsert
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The entries above a failed block in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `Site.marked_gap`: the index with another set of changed entries is apart from the stack.
  * `mark_entry`: the function changes the status of one entry, but not the flag for a failed
    block, and adds the entry to the set of changed entries.
  * `mark_entries`: it does this for each entry above the failed block.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host IndexCover
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (markParts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x x' : BlockHeader} {rest : Branch} {fs a c w y : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory} {g : Flags}

/-- The index with another set of changed entries is apart from the other places. Each new node
was not in use at the start. -/
theorem Site.marked_gap (site : Site p (user p) lib H P genesis I x fs a c cost r m) {t : Shape}
    {key : Word → Word} (origin : ∀ s ∈ setParts (c + 2176#64) t.list,
      s ∈ setParts (c + 2176#64) I.changed.list ∨ Unused H m s) :
    ∀ q ∈ (I.withChanged t key).parts c, Apart (wholeOf r) q ∧ Apart (r 2, 72) q ∧
      (r 1 ≠ 0#64 → Apart (r 1, 8) q) := by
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

/-- A word of 32 bits fits a word of 64 bits. -/
private theorem low_word (v : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 v)) = BitVec.setWidth 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-- The function sets the flag 64 in the lower half of a word. The flag 32 stays the same. -/
private theorem keeps_flag (v : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 32 v ||| 64#32) &&& 32#64 = v &&& 32#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  by_cases five : i = 5
  · subst five
    rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_mod_two_pow,
      show Nat.testBit (64 % 2 ^ 32) 5 = false by decide]
    simp
  · have : (32 % 2 ^ 64).testBit i = false := by
      rw [show 32 % 2 ^ 64 = 2 ^ 5 by decide, Nat.testBit_two_pow]
      simpa using Ne.symm five
    rw [this, Bool.and_false, Bool.and_false]

set_option maxRecDepth 65536 in
/-- The function marks one entry. -/
theorem mark_entry (marked : Marked p H fs c I x R d r m heap)
    (site : Site p (user p) lib H P genesis I x fs a c cost r m) (cover : IndexCover p lib H)
    (all : stackOf r ∈ R) (marks : ∀ q ∈ markParts I c, q ∈ R) (few : d + 1 ≤ cost)
    (regs : Marking c w r u heap) (u15 : u 15 = y + 40#64) (mem : y ∈ I.nodes)
    (place : readLE heap (r 4 - 176#64) 8 = y + 40#64)
    (entry : EntryAt (user p) (y + 40#64) x' rest m) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1600#64, u, g, heap, fs⟩
      (Reached (if rest.tip = w then coreAMD64AcceptBlockHeaderBase + 1646#64 else
        coreAMD64AcceptBlockHeaderBase + 1600#64) fs fun v out => Marking c w r v out ∧
          v 15 = rest.tip ∧ readLE out (r 4 - 176#64) 8 = rest.tip ∧
            Marked p H fs c I x R (d + 1) r m out) := by
  obtain ⟨now, ⟨t, key, index, origin⟩, fresh⟩ := marked
  have ⟨⟨u4, u5, df⟩, u1, u3, u12, u14, s2, s1⟩ := regs
  have stack := site.stack
  have ⟨guard, guardFixed, hold, bytes, null⟩ := site.host
  have own : Owned (reads p) (writes p) 4 (y + 128#64, 4) := index.status _ mem
  have code' := now.frame.code.index .acceptBlockHeader
  x_run code' 1605
  refine leads_pause (known := fun e => Changes [(y + 128#64, 4)] heap e ∧
    readLE e (y + 128#64) 4 = BitVec.setWidth 64
      (BitVec.setWidth 32 (readLE heap (y + 128#64) 4) ||| 64#32)) ⟨by region, by
      x_fact
      rw [BitVec.ushiftRight_zero, low_word]⟩ ?_
  clear code'
  rintro e ⟨stores, value⟩
  have keep : readLE heap (y + 128#64) 4 &&& 32#64 ≠ 0#64 →
      readLE e (y + 128#64) 4 &&& 32#64 ≠ 0#64 := by
    rw [value, keeps_flag]
    exact id
  obtain ⟨step, same, index⟩ := index.flagged mem stores (fun zero => null zero.2) keep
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
  have locals : Copy heap e (r 4 - 232#64) (r 4 - 232#64) 64 := changes_copy stores
    (List.forall_mem_singleton.mpr ((stackGap.mono (by region)).mono_right inner).symm)
  simp only [subLiteral] at place s1 s2 locals
  have place1 : readLE e (r 4 + 18446744073709551440#64) 8 = y + 40#64 := by x_fact
  have s1 : readLE e (r 4 + 18446744073709551384#64) 8 = r 6 + 4#64 := by x_fact
  have s2 : readLE e (r 4 + 18446744073709551424#64) 8 = r 2 := by x_fact
  clear stores locals value
  have code' := now1.frame.code.index .acceptBlockHeader
  x_run code'
  refine leads_pause (known := fun out => ∃ mid, Changes [(r 4 - 232#64, 64)] e mid ∧
    Changes [(r 4 - 240#64, 8)] mid out ∧ Changes [(r 4 - 240#64, 72)] e out ∧
    readLE mid (r 4 - 232#64) 8 = r 6 + 4#64 ∧ readLE mid (r 4 - 200#64) 8 = w ∧
    readLE mid (r 4 - 192#64) 8 = r 2 ∧ readLE mid (r 4 - 176#64) 8 = y + 40#64 ∧
    readLE out (r 4 - 240#64) 8 = 4209479#64)
    ⟨storeLE 8 e (r 4 + 18446744073709551416#64) w, by region, ?_, by region, by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · generalize storeLE 8 e (r 4 + 18446744073709551416#64) w = mid
    region
  clear code'
  rintro old ⟨mid, stores, push, total, s1, s5, s2, place, back⟩
  obtain ⟨_, now, stay⟩ := now1.stored site all stores
  have fresh := now.fresh site fresh1 stay
  obtain ⟨now, stay, locals⟩ := now.pushed site all (changes_parts push (by
    simpa using by region))
  have fresh := now.fresh site fresh stay
  have clear := site.marked_gap (key := key) origin
  have null' : ¬(user p).readable 0#64 := fun zero => null zero.2
  have index := index.since (.changes total (List.forall_mem_singleton.mpr (taken_part
    (now1.texts.step.owned site.stackTaken)
      (show Part (r 4 - 240#64, 72) (wholeOf r) by region)))) (changes_frozen total (by
      simpa using by region)) null' (List.forall_mem_singleton.mpr fun q mem =>
        (clear q mem).1.mono (by region))
  simp only [subLiteral] at s1 s2 s5 place back locals
  have place : readLE old (r 4 + 18446744073709551440#64) 8 = y + 40#64 := by x_fact
  have s1 : readLE old (r 4 + 18446744073709551384#64) 8 = r 6 + 4#64 := by x_fact
  have s2 : readLE old (r 4 + 18446744073709551424#64) 8 = r 2 := by x_fact
  have s5 : readLE old (r 4 + 18446744073709551416#64) 8 = w := by x_fact
  clear stores push total locals
  have low : r 4 + 18446744073709551376#64 - 4232#64 = r 4 - 4472#64 := by
    simp only [subLiteral, BitVec.add_assoc, addLiterals]
  have area : Part (r 4 - 4472#64, 4240) (wholeOf r) := by region
  have taken := now.texts.step.owned site.stackTaken
  have setGap (q : Word × Nat) (mem : q ∈ setParts (c + 2176#64) t.list) :
      q ∈ (I.withChanged t key).parts c := (I.withChanged t key).changed_part mem
  x_heap (leads_entryInsert (H := H) (h := c + 2176#64) (t := t) (key := key) (k := y + 40#64)
    site.host now.frame.code.index (by
      constructor <;> try simp only [↓readPut]
      case cover => exact cover
      case link => x_side
      case df => x_side
      case stack => rw [low]; region
      case top => region
      case stackTaken => rw [low]; exact taken_part taken area
      case set => exact index.changed
      case gap => rw [low]; exact fun q mem => (clear q (setGap q mem)).1.mono area
      case r7 => rw [BitVec.add_assoc]; rfl
      case shown => region
      case taken => exact taken_part taken (by region)
      case away => rw [low]; region
      case value => x_fact
      case room => exact now.room site 1 (by omega))) with q out same2 keeps2 ⟨joined, step2⟩
  simp only [setInsertParts, ↓readPut, low] at step2
  have inner : Part (r 4 - 4472#64, 4232) (r 4 - 4472#64, 4240) := .head (by decide)
  obtain ⟨t', key', index, origin'⟩ := index.joined joined step2 same2 null' fun q mem =>
    (clear q mem).1.mono (inner.trans area)
  have gone (q : Word × Nat) (mem : q ∈ (r 4 - 4472#64, 4232) :: setParts (c + 2176#64) t.list) :
      Part q (AcceptHeader.deep r) ∨ Apart (wholeOf r) q :=
    (List.mem_cons.mp mem).elim (fun eq => .inl (by rw [eq]; region))
      fun mem => .inr (clear q (setGap q mem)).1
  have locals := now.locals site step2 (by simp) fun q mem => (gone q mem).elim
    (fun part => (show Apart (AcceptHeader.deep r) (r 4 - 232#64, 64) by region).mono part)
    fun gap => (gap.mono (by region)).symm
  simp only [subLiteral] at locals
  have s1 : readLE out (r 4 + 18446744073709551384#64) 8 = r 6 + 4#64 := by x_fact
  have s2 : readLE out (r 4 + 18446744073709551424#64) 8 = r 2 := by x_fact
  have s5 : readLE out (r 4 + 18446744073709551416#64) 8 = w := by x_fact
  have now2 := now.other site step2 same2 (List.forall_mem_cons.mpr ⟨.inl ⟨_, all, by region⟩,
    fun q mem => (origin q mem).imp_left fun old => ⟨q, marks q (List.mem_append_right _ old),
      .refl⟩⟩) gone
  have fresh2 := now2.fresh site fresh (step2.copy fresh.taken (List.forall_mem_cons.mpr
    ⟨site.stateGap.mono (inner.trans area), fun q mem => (clear q (setGap q mem)).2.1.symm⟩))
  have entry := entry.frozen now2.same
  have ⟨links, linksFixed⟩ := entry.links.user
  have previous := entry.previous
  have code' := now2.frame.code.index .acceptBlockHeader
  x_run code' 1600 1646
  refine leads_pause (known := fun e => Changes [(r 4 - 232#64, 64)] out e ∧
    readLE e (r 4 - 232#64) 8 = r 6 + 4#64 ∧ readLE e (r 4 - 192#64) 8 = r 2 ∧
    readLE e (r 4 - 176#64) 8 = rest.tip) ⟨by region, by x_fact, by x_fact, by x_fact⟩ ?_
  clear code'
  rintro last ⟨stores, s1, s2, place⟩
  have origin2 (q : Word × Nat) (mem : q ∈ setParts (c + 2176#64) t'.list) :
      q ∈ setParts (c + 2176#64) I.changed.list ∨ Unused H m q :=
    (origin' q mem).elim (origin q) fun new => .inr (new.since now.texts.step)
  have locals : Part (r 4 - 232#64, 64) (wholeOf r) := by region
  obtain ⟨same3, now3, stay⟩ := now2.stored site all stores
  refine .done ⟨rfl, rfl, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, s2, s1⟩, by x_fact, place, now3,
    ⟨t', key', ?_, origin2⟩, now3.fresh site fresh2 stay⟩
  rotate_right
  · refine index.since (.changes stores (List.forall_mem_singleton.mpr
      (taken_part (now2.texts.step.owned site.stackTaken) locals))) same3 null'
        (List.forall_mem_singleton.mpr fun q mem => ?_)
    exact (site.marked_gap (key := key') origin2 q mem).1.mono locals
  all_goals x_fact

/-- The function marks the entries of a branch until it reaches the failed entry. -/
theorem mark_entries (site : Site p (user p) lib H P genesis I x fs a c cost r m)
    (cover : IndexCover p lib H) (all : stackOf r ∈ R) (marks : ∀ q ∈ markParts I c, q ∈ R)
    (es : Branch) (chain : BranchAt (user p) es m)
    (inside : ∀ e ∈ es, ∃ y ∈ I.nodes, e.1 = y + 40#64) (failed : w ∈ es.map Prod.fst)
    (above : es.tip ≠ w) (few : d + es.length ≤ cost) (marked : Marked p H fs c I x R d r m heap)
    (regs : Marking c w r u heap) (u15 : u 15 = es.tip)
    (place : readLE heap (r 4 - 176#64) 8 = es.tip) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 1600#64, u, g, heap, fs⟩
      (Reached (coreAMD64AcceptBlockHeaderBase + 1646#64) fs fun v out =>
        Marking c w r v out ∧ Marked p H fs c I x R (d + es.length) r m out) := by
  induction es generalizing d u g heap with
  | nil => simp at failed
  | cons e rest ih =>
    obtain ⟨y, mem, eq⟩ := inside e (.head _)
    obtain ⟨b, x'⟩ := e
    obtain rfl : b = y + 40#64 := eq
    rw [List.length_cons] at few ⊢
    refine from_there (mark_entry marked site cover all marks (by omega) regs u15 mem place
      chain.1) ?_
    rintro v g out ⟨regs, v15, place, marked⟩
    by_cases last : Branch.tip rest = w
    · rw [ite_eq_left last]
      exact reached ⟨regs, marked.less (by omega)⟩
    · rw [ite_eq_right last]
      have failed : w ∈ rest.map Prod.fst := by
        rcases List.mem_cons.mp failed with same | mem
        · exact absurd same.symm above
        · exact mem
      refine from_there (ih chain.2 (fun e mem => inside e (.tail _ mem)) failed last (by omega)
        marked regs v15 place) ?_
      rintro v g out ⟨regs, marked⟩
      exact reached ⟨regs, marked.less (by omega)⟩

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
