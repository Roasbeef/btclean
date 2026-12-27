import BtcLean.Impl.ISA.HeapTrailApart
import BtcLean.Impl.ISA.RV64.CoreEvalGrowStart
import BtcLean.Impl.ISA.RV64.CoreTransfer
import BtcLean.Impl.ISA.Slices

/-!
  # Filling the new stack element on RV64

  The new header stands behind the place of the old ones. Its contents go
  to a block of the exact size.

  Checked claims:
  * With and without contents the routine reaches +196 with a complete
    new element, and the old headers are still in the old block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell sp back vec out item ptr array a guard : Word}
  {mine rs news : List (Word × Nat)}
  {k cap c : Nat} {g : Nat → Word} {u v t : State} {rows : List StackRow} {bytes : List UInt8}
  {post : State → Prop}

/-- The place of the new header is part of the new block. -/
theorem place_inside (n : Nat) (small : n ≤ 4000256) :
    Part (array + word (24 * n), 24) (array, 24 * grown n) := by
  refine Part.at_ (s := (array, 24 * grown n)) (word (24 * n)) 24 ?_
  rw [X86.Counts.value (by omega)]
  dsimp only [grown]
  omega

/-- The place of a header is aligned. -/
theorem header_even (even : array.toNat % 8 = 0) (n : Nat) :
    (array + word (24 * n)).toNat % 8 = 0 := by
  rw [word]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The copy has finished. -/
theorem growDone (frame : StackFrame S 4096 112 sp) (small : rows.length ≤ 4000256)
    (work : HeapWork H S base heap ((a, bytes.length) ::
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)) k)
    (trail : HeapTrail H [growRange sp] start heap
      [(a, bytes.length), (array, 24 * grown rows.length)])
    (saved : Slots heap sp (growSaved g guard back))
    (first : readLE heap (array + word (24 * rows.length)) 8 = a)
    (stop : readLE heap (array + word (24 * rows.length) + 16#64) 8 = a + word bytes.length)
    (keep : Changes [(a, bytes.length), callRange sp] heap t.mem)
    (pc : t.pc = growEntry + 196) (hold : GrowHold sp vec out cell rows.length g t.regs)
    (outer : t.regs 20 = array) (place : t.regs 23 = array + word (24 * rows.length))
    (block : t.regs 24 = a) (size : t.regs 25 = word bytes.length)
    (data : ShaReply.argument t.mem a (word bytes.length) = bytes) (pos : bytes.length ≠ 0)
    (nonnull : a ≠ 0) (some : array ≠ 0) (even : array.toNat % 8 = 0) :
    GrowFilled H S base start cell sp g guard back vec out cap rows bytes mine k array a t := by
  have low : Part (callRange sp) S := frame.slot _ _ (by decide)
  have mem0 : (a, bytes.length) ∈ (a, bytes.length) ::
    (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := List.mem_cons_self
  have mem1 : (array, 24 * grown rows.length) ∈ (a, bytes.length) ::
    (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  have inside : ∀ q ∈ [(a, bytes.length), callRange sp], ∃ z ∈ S :: (a, bytes.length) ::
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine), Part q z := by
    refine List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_of_mem _ mem0, .refl⟩, ?_⟩
    exact List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, low⟩
  have far (o : Word) (n : Nat) (fit : (o + 4096#64).toNat + n ≤ 4208)
      (gap : SlotsApart (18446744073709547520#64, 4096) (o, n)) :
      Clear [(a, bytes.length), callRange sp] (sp + o) n :=
    Clear.apart (r := (sp + o, n)) (List.forall_mem_cons.mpr
      ⟨(work.away _ mem0).mono_right (frame.slot o n fit), List.forall_mem_singleton.mpr gap.spots⟩)
  have clear : Clear [(a, bytes.length), callRange sp] (array + word (24 * rows.length)) 24 :=
    Clear.apart (r := (array + word (24 * rows.length), 24)) (List.forall_mem_cons.mpr
      ⟨((List.pairwise_cons.mp work.apart).1 _ List.mem_cons_self).mono_right
        (place_inside _ small), List.forall_mem_singleton.mpr
        (((work.away _ mem1).mono (place_inside _ small)).mono_right low).symm⟩)
  have clear0 : Clear [(a, bytes.length), callRange sp] (array + word (24 * rows.length)) 8 := by
    simpa using clear.field 0 8 (by decide)
  rw [show [(a, bytes.length), (array, 24 * grown rows.length)] =
    scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)] by rw [blocks_some pos]; rfl]
    at trail
  refine ⟨pc, hold, outer, place, block, size, ?_, ?_,
    saved.changes keep (far 8#64 104 (by decide) (by decide)) (by simp [growSaved]),
    (keep.read clear0).trans first, (keep.read (clear.field 16 8 (by decide))).trans stop, data,
    ⟨fun eq => absurd eq pos, fun eq => absurd eq nonnull⟩, some, even⟩
  · rw [blocks_some pos]
    exact work.changes keep inside
  · refine trail.changes keep (fun q mem => work.owned (inside q mem)) ?_
    refine List.forall_mem_cons.mpr ⟨⟨_, by simp [blocks_some pos], .refl⟩, ?_⟩
    exact List.forall_mem_singleton.mpr ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩

/-- A change of the new header keeps the storage, the bound and the saved
words. -/
private theorem headerStore (frame : StackFrame S 4096 112 sp) (small : rows.length ≤ 4000256)
    (work : HeapWork H S base m mine k)
    (mem1 : (array, 24 * grown rows.length) ∈ mine)
    (trail : HeapTrail H [growRange sp] start m news)
    (mem2 : (array, 24 * grown rows.length) ∈ news)
    (saved : Slots m sp (growSaved g guard back))
    (keep : Changes [(array + word (24 * rows.length), 24)] m heap) :
    HeapWork H S base heap mine k ∧ HeapTrail H [growRange sp] start heap news ∧
      Slots heap sp (growSaved g guard back) := by
  have place := place_inside (array := array) _ small
  have inside : ∀ q ∈ [(array + word (24 * rows.length), 24)], ∃ z ∈ S :: mine, Part q z :=
    List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ mem1, place⟩
  refine ⟨work.changes keep inside, trail.changes keep (fun q mem => work.owned (inside q mem))
    (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ mem2, place⟩),
    saved.changes keep (lo := 8#64) (n := 104) (Clear.apart (r := (sp + 8#64, 104))
      (List.forall_mem_singleton.mpr
      (((work.away _ mem1).mono place).mono_right (frame.slot _ _ (by decide)))))
      (by simp [growSaved])⟩

/-- The contents are copied to their own block. -/
private theorem growBytes (ses : Session p H lib S base cell) (linked : Linked p base)
    (frame : StackFrame S 4096 112 sp)
    (h : GrowCall p H S cell sp g m back vec out cap rows item ptr c bytes u)
    (pc : v.pc = growEntry + 152) (hold : GrowHold sp vec out cell rows.length g v.regs)
    (r20 : v.regs 20 = array) (r23 : v.regs 23 = array + word (24 * rows.length))
    (r24 : v.regs 24 = item) (r26 : v.regs 26 = word bytes.length)
    (some : array ≠ 0) (even : array.toNat % 8 = 0) (nonnull : v.regs 10 ≠ 0)
    (pos : bytes.length ≠ 0)
    (work : HeapWork H S base v.mem ((v.regs 10, bytes.length) ::
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)) k)
    (trail : HeapTrail H [growRange sp] u.mem v.mem
      [(v.regs 10, bytes.length), (array, 24 * grown rows.length)])
    (words : Slots v.mem sp (growSaved g guard back))
    (next : ∀ t a, GrowFilled H S base u.mem cell sp g guard back vec out cap rows bytes mine k
      array a t → Served p lib post t) : Served p lib post v := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have short := h.short
  have mem1 : (array, 24 * grown rows.length) ∈ (v.regs 10, bytes.length) ::
    (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  have mem0 : (v.regs 10, bytes.length) ∈ (v.regs 10, bytes.length) ::
    (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  have place := place_inside (array := array) _ small
  have write : Span p.writable (array + word (24 * rows.length)) 24 :=
    ses.writable work (r := (_, 24)) ⟨_, List.mem_cons_of_mem _ mem1, place⟩
  have into : Span p.writable (v.regs 10) bytes.length :=
    ses.writable work (r := (_, _)) ⟨_, List.mem_cons_of_mem _ mem0, .refl⟩
  have source := h.source_kept trail.keeps
  have code := linked.work ses work
  obtain ⟨t, path, heap, holdT, t20, t23, t24, t25, keep, first, stop, rest⟩ :=
    growPlace (m := v.mem) (r := v.regs) code hold r20 r23 r24 r26 rfl write
      (header_even even _) h.header h.itemEven source.1 source.2.1 (by omega) short
      ⟨Nat.mod_one _, by simpa using h.contents.field 0 1 (by omega)⟩
      ⟨Nat.mod_one _, by simpa using into.field 0 1 (by omega)⟩
  rw [← pc] at path
  refine .code path ?_
  obtain ⟨workH, trailH, wordsH⟩ := headerStore frame small work mem1 trail (by simp) words keep
  have dataH := (h.source_kept trailH.keeps).2.2
  by_cases single : bytes.length = 1
  · rw [ite_eq_left single] at rest
    refine next t (v.regs 10) (growDone frame small workH trailH wordsH first stop ?_ rest.1 holdT
      t20 t23 t24 t25 ?_ pos nonnull some even)
    · rw [rest.2]
      exact .store List.mem_cons_self (off := 0) (by omega) (by simp) _ _
    · rw [single] at dataH ⊢
      rw [← dataH, rest.2, slice_one, slice_one]
      congr 2
      simp [storeLE, readLE]
  rw [ite_eq_right single] at rest
  obtain ⟨pcT, link, mem, dst, src, count⟩ := rest
  subst mem
  refine transfer ses frame (by decide) ⟨pcT, rfl, link, holdT.all.1, fun _ _ => rfl⟩ (by decide)
    (.inl rfl) workH trailH growRange_low dst src count (by omega) h.contents
    (h.contentsAway.mono (frame.slot _ _ (by decide))) ⟨_, List.mem_cons_of_mem _ mem0, .refl⟩
    ((work.away _ mem0).mono_right (frame.slot _ _ (by decide))).symm ⟨_, by simp, .refl⟩
    fun w site keepW same _ _ _ => ?_
  exact next w (v.regs 10) (growDone frame small workH trailH wordsH first stop keepW site.pc
    (holdT.returned site) ((site.kept 20 (by simp [CoreSha.saved])).trans t20)
    ((site.kept 23 (by simp [CoreSha.saved])).trans t23)
    ((site.kept 24 (by simp [CoreSha.saved])).trans t24)
    ((site.kept 25 (by simp [CoreSha.saved])).trans t25)
    ((moved_argument (by omega) same).trans dataH) pos nonnull some even)

/-- From the first storage call to the complete element. -/
theorem growFill (ses : Session p H lib S base cell) (linked : Linked p base)
    (frame : StackFrame S 4096 112 sp)
    (h : GrowCall p H S cell sp g m back vec out cap rows item ptr c bytes u)
    (pc : v.pc = growEntry + 446) (hold : GrowHold sp vec out cell rows.length g v.regs)
    (r23 : v.regs 23 = word (24 * rows.length)) (r24 : v.regs 24 = item)
    (some : v.regs 10 ≠ 0) (even : (v.regs 10).toNat % 8 = 0)
    (work : HeapWork H S base v.mem
      ((v.regs 10, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)) (k + 1))
    (trail : HeapTrail H [growRange sp] u.mem v.mem [(v.regs 10, 24 * grown rows.length)])
    (words : Slots v.mem sp (growSaved g guard back))
    (next : ∀ t array a, GrowFilled H S base u.mem cell sp g guard back vec out cap rows bytes mine
      k array a t → Served p lib post t) : Served p lib post v := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have short := h.short
  have place := place_inside (array := v.regs 10) _ small
  have mem1 := List.mem_cons_self (a := (v.regs 10, 24 * grown rows.length))
    (l := stackBlocks out cap rows ++ mine)
  have write : Span p.writable (v.regs 10 + word (24 * rows.length)) 24 :=
    ses.writable work (r := (_, 24)) ⟨_, List.mem_cons_of_mem _ mem1, place⟩
  have source := h.source_kept trail.keeps
  obtain ⟨t, path, holdT, t20, t23, keep, rest⟩ := growItem (m := v.mem) (r := v.regs)
    (linked.work ses work) hold r23 r24 rfl (BitVec.add_comm _ _) write (header_even even _)
    h.header h.itemEven source.1 source.2.1 h.short
  rw [← pc] at path
  refine .code path ?_
  obtain ⟨workT, trailT, wordsT⟩ := headerStore frame small work mem1 trail (by simp) words keep
  by_cases none : bytes = []
  · subst none
    rw [List.length_nil, ite_eq_left rfl] at rest
    obtain ⟨pc1, block, size, first, stop⟩ := rest
    exact next t (v.regs 10) 0 ⟨pc1, holdT, t20, t23, block, size, workT.fewer, trailT, wordsT,
      first, stop, by simp [ShaReply.argument, word], by simp, some, even⟩
  rw [ite_eq_right (by simpa using none)] at rest
  obtain ⟨pc1, link, t24, t26, arg⟩ := rest
  have pos : bytes.length ≠ 0 := by simpa using none
  refine createBlock ses frame (by decide) ⟨pc1, rfl, link, holdT.all.1, fun _ _ => rfl⟩ (by decide)
    workT trailT growRange_low arg (by omega) (by unfold heapLimit; omega)
    fun w site nonnull keepW workW trailW => ?_
  have own := grow_slots frame workT 8#64 104 (by decide) (callRange_far _ _ (by decide))
  exact growBytes ses linked frame h site.pc (holdT.returned site)
    ((site.kept 20 (by simp [saved])).trans t20) ((site.kept 23 (by simp [saved])).trans t23)
    ((site.kept 24 (by simp [saved])).trans t24) ((site.kept 26 (by simp [saved])).trans t26)
    some even nonnull pos workW trailW (wordsT.keeps keepW own.1 own.2 (by simp [growSaved]))
    fun t a => next t (v.regs 10) a

end BtcLean.Impl.ISA.RV64.CoreEval
