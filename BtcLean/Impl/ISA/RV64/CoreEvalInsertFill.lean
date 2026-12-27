import BtcLean.Impl.ISA.RV64.CoreEvalGrowFill
import BtcLean.Impl.ISA.RV64.CoreEvalInsertFilled
import BtcLean.Impl.ISA.RV64.CoreEvalInsertion

/-!
  # The larger block and the new element of an insertion on RV64

  This joins the first three storage calls with the code between them.

  Checked claims:
  * After the calls the routine owns the new outer block and the block of
    the new element, and the old stack has not changed.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {Code : Memory → Prop} {P : InsertPlan} {base start m heap : Memory}
  {cell sp vec out item ptr guard back array a : Word} {mine rs : List (Word × Nat)}
  {vals : List (Word × Word)} {i n k cap c : Nat} {g : Nat → Word} {u v t : State}
  {rows : List StackRow} {bytes : List UInt8} {post : State → Prop}

/-- The saved words are in the range of the function. -/
theorem insertFrame_range : Part (insertFrame sp) (growRange sp) :=
  growRange_slot _ _ (by decide)

/-- The place of the new header is part of the new block. -/
theorem middle_inside (le : i ≤ n) (small : n ≤ 4000256) :
    Part (array + word (24 * i), 24) (array, 24 * grown n) := by
  refine Part.at_ (s := (array, 24 * grown n)) (word (24 * i)) 24 ?_
  rw [X86.Counts.value (by omega)]
  dsimp only [grown]
  omega

/-- Storage calls keep the saved words. -/
private theorem spilled (frame : StackFrame S 4096 112 sp) (work : HeapWork H S base m mine k)
    (saved : Slots m sp vals) (keep : H.Keeps rs m heap)
    (far : ∀ r ∈ rs, Apart r (sp + 8#64, 104)) (fit : ∀ v ∈ vals, (v.1 - 8#64).toNat + 8 ≤ 104) :
    Slots heap sp vals :=
  have own := grow_slots frame work 8#64 104 (by decide) far
  saved.keeps keep own.1 own.2 fit

/-- Changes to the new header keep the storage and the saved words. -/
private theorem insertStep (frame : StackFrame S 4096 112 sp) {blocks news : List (Word × Nat)}
    (work : HeapWork H S base m blocks k) (trail : HeapTrail H [growRange sp] start m news)
    (own : ∃ b ∈ blocks, Part (array + word (24 * i), 24) b)
    (new : ∃ b ∈ news, Part (array + word (24 * i), 24) b)
    (saved : Slots m sp vals) (fit : ∀ v ∈ vals, (v.1 - 8#64).toNat + 8 ≤ 104)
    (keep : Changes [(array + word (24 * i), 24)] m heap) :
    HeapWork H S base heap blocks k ∧ HeapTrail H [growRange sp] start heap news ∧
      Slots heap sp vals := by
  obtain ⟨b, mem, part⟩ := own
  obtain ⟨b', mem', part'⟩ := new
  have inside : ∀ q ∈ [(array + word (24 * i), 24)], ∃ z ∈ S :: blocks, Part q z :=
    List.forall_mem_singleton.mpr ⟨b, List.mem_cons_of_mem _ mem, part⟩
  exact ⟨work.changes keep inside, trail.changes keep (fun q mem => work.owned (inside q mem))
    (List.forall_mem_singleton.mpr ⟨b', by simp [mem'], part'⟩),
    saved.changes keep (Clear.apart (r := (sp + 8#64, 104)) (List.forall_mem_singleton.mpr
      (((work.away _ mem).mono part).mono_right (frame.slot _ _ (by decide))))) fit⟩

/-- The contents have their block and their copy. -/
private theorem insertDone (frame : StackFrame S 4096 112 sp) (le : i ≤ n) (small : n ≤ 4000256)
    (work : HeapWork H S base heap ((a, bytes.length) :: (array, 24 * grown n) :: mine) k)
    (trail : HeapTrail H [growRange sp] start heap [(a, bytes.length), (array, 24 * grown n)])
    (saved : Slots heap sp P.vals) (fit : ∀ v ∈ P.vals, (v.1 - 8#64).toNat + 8 ≤ 104)
    (first : readLE heap (array + word (24 * i)) 8 = a)
    (stop : readLE heap (array + word (24 * i) + 16#64) 8 = a + word bytes.length)
    (keep : Changes [(a, bytes.length), callRange sp] heap t.mem)
    (site : CallSite sp (P.filledRegs array a) P.filled t)
    (data : ShaReply.argument t.mem a (word bytes.length) = bytes) (pos : bytes.length ≠ 0)
    (nonnull : a ≠ 0) (some : array ≠ 0) (even : array.toNat % 8 = 0) :
    InsertFilled H P S base start sp n i bytes mine k array a t := by
  have low : Part (callRange sp) S := frame.slot _ _ (by decide)
  have mem0 : (a, bytes.length) ∈ (a, bytes.length) :: (array, 24 * grown n) :: mine :=
    List.mem_cons_self
  have mem1 : (array, 24 * grown n) ∈ (a, bytes.length) :: (array, 24 * grown n) :: mine := by simp
  have inside : ∀ q ∈ [(a, bytes.length), callRange sp],
      ∃ z ∈ S :: (a, bytes.length) :: (array, 24 * grown n) :: mine, Part q z :=
    List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_of_mem _ mem0, .refl⟩,
      List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, low⟩⟩
  have clear : Clear [(a, bytes.length), callRange sp] (array + word (24 * i)) 24 :=
    Clear.apart (r := (array + word (24 * i), 24)) (List.forall_mem_cons.mpr
      ⟨((List.pairwise_cons.mp work.apart).1 _ List.mem_cons_self).mono_right
        (middle_inside le small), List.forall_mem_singleton.mpr
        (((work.away _ mem1).mono (middle_inside le small)).mono_right low).symm⟩)
  have clear0 : Clear [(a, bytes.length), callRange sp] (array + word (24 * i)) 8 := by
    simpa using clear.field 0 8 (by decide)
  have far : Clear [(a, bytes.length), callRange sp] (sp + 8#64) 104 :=
    Clear.apart (r := (sp + 8#64, 104)) (List.forall_mem_cons.mpr
      ⟨(work.away _ mem0).mono_right (frame.slot _ _ (by decide)), List.forall_mem_singleton.mpr
        (show SlotsApart (18446744073709547520#64, 4096) (8#64, 104) by decide).spots⟩)
  rw [show [(a, bytes.length), (array, 24 * grown n)] =
    scriptBlocks a bytes.length ++ [(array, 24 * grown n)] by rw [blocks_some pos]; rfl] at trail
  refine ⟨site, ?_, ?_, saved.changes keep far fit, (keep.read clear0).trans first,
    (keep.read (clear.field 16 8 (by decide))).trans stop, data,
    ⟨fun eq => absurd eq pos, fun eq => absurd eq nonnull⟩, some, even⟩
  · rw [blocks_some pos]
    exact work.changes keep inside
  · refine trail.changes keep (fun q mem => work.owned (inside q mem)) ?_
    refine List.forall_mem_cons.mpr ⟨⟨_, by simp [blocks_some pos], .refl⟩, ?_⟩
    exact List.forall_mem_singleton.mpr ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩

/-- The contents are copied to their own block. -/
private theorem insertBytes (ses : Session p H lib S base cell)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P cell sp vec out item ptr guard back g i rows.length
      bytes.length) (frame : StackFrame S 4096 112 sp)
    (h : Insertion p H S sp m vec out cap rows i item ptr c bytes)
    (site : CallSite sp (P.itemRegs array) P.itemBack v) (some : array ≠ 0)
    (even : array.toNat % 8 = 0) (nonnull : v.regs 10 ≠ 0) (pos : bytes.length ≠ 0)
    (work : HeapWork H S base v.mem
      ((v.regs 10, bytes.length) :: (array, 24 * grown rows.length) :: mine) k)
    (trail : HeapTrail H [growRange sp] m v.mem
      [(v.regs 10, bytes.length), (array, 24 * grown rows.length)])
    (saved : Slots v.mem sp P.vals)
    (next : ∀ t a, InsertFilled H P S base m sp rows.length i bytes mine k array a t →
      Served p lib post t) : Served p lib post v := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have short := h.short
  have mem1 : (array, 24 * grown rows.length) ∈
    (v.regs 10, bytes.length) :: (array, 24 * grown rows.length) :: mine := by simp
  have mem0 : (v.regs 10, bytes.length) ∈
    (v.regs 10, bytes.length) :: (array, 24 * grown rows.length) :: mine := by simp
  have place := middle_inside (array := array) h.place small
  have write : Span p.writable (array + word (24 * i)) 24 :=
    ses.writable work (r := (_, 24)) ⟨_, List.mem_cons_of_mem _ mem1, place⟩
  have into : Span p.writable (v.regs 10) bytes.length :=
    ses.writable work (r := (_, _)) ⟨_, List.mem_cons_of_mem _ mem0, .refl⟩
  have source := h.source_kept trail.keeps
  obtain ⟨t, path, heap, keep, first, stop, rest⟩ := code.copy (r := v.regs) (codeW work) site.top
    site.kept rfl write (header_even even _) h.header h.itemEven source.1 source.2.1 (by omega)
    ⟨Nat.mod_one _, by simpa using h.contents.field 0 1 (by omega)⟩
    ⟨Nat.mod_one _, by simpa using into.field 0 1 (by omega)⟩
  rw [← site.pc] at path
  refine .code path ?_
  obtain ⟨workH, trailH, savedH⟩ := insertStep frame work trail ⟨_, mem1, place⟩
    ⟨_, by simp, place⟩ saved code.fits keep
  have dataH := (h.source_kept trailH.keeps).2.2
  by_cases single : bytes.length = 1
  · rw [ite_eq_left single] at rest
    refine next t (v.regs 10) (insertDone frame h.place small workH trailH savedH code.fits first
      stop ?_ rest.1 ?_ pos nonnull some even)
    · rw [rest.2]
      exact .store List.mem_cons_self (off := 0) (by omega) (by simp) _ _
    · rw [single] at dataH ⊢
      rw [← dataH, rest.2, slice_one, slice_one]
      congr 2
      simp [storeLE, readLE]
  rw [ite_eq_right single] at rest
  obtain ⟨call, dst, src, count⟩ := rest
  have same := call.mem
  subst same
  refine transfer ses frame (by decide) call code.even.2.2.1 (.inl rfl) workH trailH
    growRange_low dst src count (by omega) h.contents
    (h.contentsAway.mono (frame.slot _ _ (by decide))) ⟨_, List.mem_cons_of_mem _ mem0, .refl⟩
    ((work.away _ mem0).mono_right (frame.slot _ _ (by decide))).symm ⟨_, by simp, .refl⟩
    fun w site keepW same _ _ _ => ?_
  exact next w (v.regs 10) (insertDone frame h.place small workH trailH savedH code.fits first stop
    keepW site ((moved_argument (by omega) same).trans dataH) pos nonnull some even)

/-- From the return of the first request to the complete element. -/
private theorem insertItem (ses : Session p H lib S base cell)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P cell sp vec out item ptr guard back g i rows.length
      bytes.length) (frame : StackFrame S 4096 112 sp)
    (h : Insertion p H S sp m vec out cap rows i item ptr c bytes)
    (site : CallSite sp P.outerRegs P.outerBack v) (some : v.regs 10 ≠ 0)
    (even : (v.regs 10).toNat % 8 = 0)
    (work : HeapWork H S base v.mem ((v.regs 10, 24 * grown rows.length) :: mine) (k + 1))
    (trail : HeapTrail H [growRange sp] m v.mem [(v.regs 10, 24 * grown rows.length)])
    (saved : Slots v.mem sp P.vals)
    (next : ∀ t array a, InsertFilled H P S base m sp rows.length i bytes mine k array a t →
      Served p lib post t) : Served p lib post v := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have short := h.short
  have mem1 : (v.regs 10, 24 * grown rows.length) ∈
    (v.regs 10, 24 * grown rows.length) :: mine := List.mem_cons_self
  have place := middle_inside (array := v.regs 10) h.place small
  have write : Span p.writable (v.regs 10 + word (24 * i)) 24 :=
    ses.writable work (r := (_, 24)) ⟨_, List.mem_cons_of_mem _ mem1, place⟩
  have source := h.source_kept trail.keeps
  obtain ⟨t, path, keep, rest⟩ := code.request (r := v.regs) (codeW work) site.top site.kept rfl
    write (header_even even _) h.header h.itemEven source.1 source.2.1
  rw [← site.pc] at path
  refine .code path ?_
  obtain ⟨workH, trailH, savedH⟩ := insertStep frame work trail ⟨_, mem1, place⟩
    ⟨_, by simp, place⟩ saved code.fits keep
  by_cases none : bytes = []
  · subst none
    rw [List.length_nil, ite_eq_left rfl] at rest
    obtain ⟨siteT, first, stop⟩ := rest
    exact next t (v.regs 10) 0 ⟨siteT, workH.fewer, trailH, savedH, first, stop,
      by simp [ShaReply.argument, word], by simp, some, even⟩
  have pos : bytes.length ≠ 0 := by simpa using none
  rw [ite_eq_right pos] at rest
  obtain ⟨call, arg⟩ := rest
  refine createBlock ses frame (by decide) call code.even.2.1 workH trailH growRange_low arg
    (by omega) (by unfold heapLimit; omega) fun w siteW nonnull keepW workW trailW => ?_
  exact insertBytes ses codeW code frame h siteW some even nonnull pos workW trailW
    (spilled frame workH savedH keepW (callRange_far _ _ (by decide)) code.fits)
    fun t a => next t (v.regs 10) a

/-- From the first request to the complete element. -/
theorem insertFill (ses : Session p H lib S base cell)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P cell sp vec out item ptr guard back g i rows.length
      bytes.length) (frame : StackFrame S 4096 112 sp)
    (h : Insertion p H S sp u.mem vec out cap rows i item ptr c bytes)
    (work : HeapWork H S base u.mem mine (k + 1 + units (24 * grown rows.length)))
    (enter : CheckedArrives p u (fun t =>
      Calling sp P.outerRegs t.mem (HeapService.new).base P.outerBack t ∧
      t.regs 10 = word (24 * grown rows.length) ∧ Changes [insertFrame sp] u.mem t.mem ∧
      Slots t.mem sp P.vals))
    (next : ∀ t array a, InsertFilled H P S base u.mem sp rows.length i bytes mine k array a t →
      Served p lib post t) : Served p lib post u := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have some : 0 < grown rows.length ∧ grown rows.length ≤ 8000512 := by unfold grown; omega
  obtain ⟨t, path, call, arg, keep, saved⟩ := enter
  have inside : ∀ q ∈ [insertFrame sp], ∃ z ∈ S :: mine, Part q z :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, insertFrame_range.trans frame.inside⟩
  have work1 := work.changes keep inside
  have trail1 := (HeapTrail.start (H := H) (rs := [growRange sp]) (m := u.mem)).changes keep
    (fun q mem => work.owned (inside q mem))
    (List.forall_mem_singleton.mpr ⟨growRange sp, by simp, insertFrame_range⟩)
  refine .code path (createGrantedLarge ses frame (by decide) call code.even.1 work1 trail1
    growRange_low arg (by omega) (by unfold largeLimit; omega) fun v site effect work2 trail2 => ?_)
  exact insertItem ses codeW code frame h site effect.nonzero
    (by have := effect.aligned; omega) work2 trail2
    (spilled frame work1 saved effect.keeps (callRange_far _ _ (by decide)) code.fits) next

end BtcLean.Impl.ISA.RV64.CoreEval
