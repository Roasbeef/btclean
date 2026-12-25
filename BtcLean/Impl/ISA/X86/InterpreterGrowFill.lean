import BtcLean.Impl.ISA.X86.InterpreterGrowStart

/-!
  # Filling the new stack element on x86-64

  The new header stands behind the place of the old ones. Its contents go
  to a block of the exact size.

  Checked claims:
  * With and without contents the routine reaches +280 with a complete
    new element, and the old headers are still in the old block.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs sp back vec out item ptr array a guard : Word}
  {mine rs news : List (Word × Nat)}
  {k cap c : Nat} {g : Nat → Word} {u v t : State} {rows : List StackRow} {bytes : List UInt8}
  {post : State → Prop}

/-- A new block overlaps nothing that was in use outside the bound. -/
theorem _root_.BtcLean.Impl.ISA.HeapTrail.apart {ok : Word → Prop} {H : Heap ok}
    {b r : Word × Nat} (h : HeapTrail H rs m heap news) (mem : b ∈ news)
    (own : H.Owned m r.1 r.2) (gap : ∀ q ∈ rs, Apart q r) : Apart b r := by
  intro x hit other
  obtain ⟨q, mem', hit'⟩ := h.fresh b mem x hit (own.hit other)
  exact gap q mem' x hit' other

/-- The stack below the function's frame, with the link of a call. -/
def growLow (sp : Word) : Word × Nat := (sp + 18446744073709547512#64, 4104)

/-- The place of the new header is part of the new block. -/
theorem place_inside (n : Nat) (small : n ≤ 1024) :
    Part (array + word (24 * n), 24) (array, 24 * grown n) := by
  refine Part.at_ (s := (array, 24 * grown n)) (word (24 * n)) 24 ?_
  rw [Counts.value (by omega)]
  dsimp only [grown]
  omega

/-- The copy has finished. -/
theorem growDone (frame : StackFrame S 4104 112 sp) (small : rows.length ≤ 1024)
    (work : HeapWork H S base heap ((a, bytes.length) ::
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)) k)
    (trail : HeapTrail H [growRange sp] start heap
      [(a, bytes.length), (array, 24 * grown rows.length)])
    (room : readLE heap (sp + 16#64) 8 = word (grown rows.length))
    (saved : Slots heap sp (growSaved g guard back))
    (first : readLE heap (array + word (24 * rows.length)) 8 = a)
    (stop : readLE heap (array + word (24 * rows.length) + 16#64) 8 = a + word bytes.length)
    (keep : Changes [(a, bytes.length), growLow sp] heap t.mem)
    (site : CallSite sp fs (growing out vec (array + word (24 * rows.length)) array rows.length)
      (growEntry + 280) t) (block : t.regs 1 = a) (size : t.regs 2 = word bytes.length)
    (data : ShaReply.argument t.mem a (word bytes.length) = bytes) (pos : bytes.length ≠ 0)
    (nonnull : a ≠ 0) (some : array ≠ 0) :
    GrowFilled H S base start fs sp g guard back vec out cap rows bytes mine k array a t := by
  have low : Part (growLow sp) S := frame.slot _ _ (by decide)
  have mem0 : (a, bytes.length) ∈ (a, bytes.length) ::
    (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := List.mem_cons_self
  have mem1 : (array, 24 * grown rows.length) ∈ (a, bytes.length) ::
    (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  have inside : ∀ q ∈ [(a, bytes.length), growLow sp], ∃ z ∈ S :: (a, bytes.length) ::
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine), Part q z := by
    refine List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_of_mem _ mem0, .refl⟩, ?_⟩
    exact List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, low⟩
  have far (o : Word) (n : Nat) (fit : (o + 4104#64).toNat + n ≤ 4216)
      (gap : SlotsApart (18446744073709547512#64, 4104) (o, n)) :
      Clear [(a, bytes.length), growLow sp] (sp + o) n :=
    Clear.apart (r := (sp + o, n)) (List.forall_mem_cons.mpr
      ⟨(work.away _ mem0).mono_right (frame.slot o n fit), List.forall_mem_singleton.mpr gap.spots⟩)
  have clear : Clear [(a, bytes.length), growLow sp] (array + word (24 * rows.length)) 24 :=
    Clear.apart (r := (array + word (24 * rows.length), 24)) (List.forall_mem_cons.mpr
      ⟨((List.pairwise_cons.mp work.apart).1 _ List.mem_cons_self).mono_right
        (place_inside _ small), List.forall_mem_singleton.mpr
        (((work.away _ mem1).mono (place_inside _ small)).mono_right low).symm⟩)
  have clear0 : Clear [(a, bytes.length), growLow sp] (array + word (24 * rows.length)) 8 := by
    simpa using clear.field 0 8 (by decide)
  rw [show [(a, bytes.length), (array, 24 * grown rows.length)] =
    scriptBlocks a bytes.length ++ [(array, 24 * grown rows.length)] by rw [blocks_some pos]; rfl]
    at trail
  refine ⟨site, block, size, ?_, ?_, (keep.read (far _ _ (by decide) (by decide))).trans room,
    saved.changes keep (far 40#64 72 (by decide) (by decide)) (by simp [growSaved]),
    (keep.read clear0).trans first, (keep.read (clear.field 16 8 (by decide))).trans stop, data,
    ⟨fun eq => absurd eq pos, fun eq => absurd eq nonnull⟩, some⟩
  · rw [blocks_some pos]
    exact work.changes keep inside
  · refine trail.changes keep (fun q mem => work.owned (inside q mem)) ?_
    refine List.forall_mem_cons.mpr ⟨⟨_, by simp [blocks_some pos], .refl⟩, ?_⟩
    exact List.forall_mem_singleton.mpr ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩

/-- An empty element needs no block. -/
private theorem growNull (frame : StackFrame S 4104 112 sp) (small : rows.length ≤ 1024)
    (work : HeapWork H S base heap
      ((array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)) (k + 1))
    (trail : HeapTrail H [growRange sp] start heap [(array, 24 * grown rows.length)])
    (room : readLE heap (sp + 16#64) 8 = word (grown rows.length))
    (saved : Slots heap sp (growSaved g guard back))
    (keep : Changes (itemRanges sp (array + word (24 * rows.length))) heap t.mem)
    (site : CallSite sp fs (growing out vec (array + word (24 * rows.length)) array rows.length)
      (growEntry + 280) t) (block : t.regs 1 = 0) (size : t.regs 2 = 0)
    (first : readLE t.mem (array + word (24 * rows.length)) 8 = 0)
    (stop : readLE t.mem (array + word (24 * rows.length) + 16#64) 8 = 0)
    (some : array ≠ 0) :
    GrowFilled H S base start fs sp g guard back vec out cap rows [] mine k array 0 t := by
  have mem1 := List.mem_cons_self (a := (array, 24 * grown rows.length))
    (l := stackBlocks out cap rows ++ mine)
  have inside : ∀ q ∈ itemRanges sp (array + word (24 * rows.length)),
      ∃ z ∈ S :: (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine),
        Part q z := by
    refine List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_of_mem _ mem1, place_inside _ small⟩, ?_⟩
    exact fun q mem => ⟨S, List.mem_cons_self, frame.slots (by decide) q mem⟩
  have far (o : Word) (n : Nat) (fit : (o + 4104#64).toNat + n ≤ 4216)
      (gap : ∀ q ∈ [((18446744073709551608#64 : Word), 8), (24#64, 8)], SlotsApart q (o, n)) :
      Clear (itemRanges sp (array + word (24 * rows.length))) (sp + o) n :=
    Clear.apart (r := (sp + o, n)) (List.forall_mem_cons.mpr
      ⟨((work.away _ mem1).mono (place_inside _ small)).mono_right (frame.slot o n fit),
        fun q mem => spots_apart (zs := [(o, n)]) (by simpa using gap) q mem _ (by simp [spots])⟩)
  refine ⟨site, block, size, (work.changes keep inside).fewer, ?_,
    (keep.read (far _ _ (by decide) (by decide))).trans room,
    saved.changes keep (far 40#64 72 (by decide) (by decide)) (by simp [growSaved]),
    first, stop, by simp [ShaReply.argument, word], by simp, some⟩
  refine trail.changes keep (fun q mem => work.owned (inside q mem)) ?_
  refine List.forall_mem_cons.mpr ⟨⟨_, by simp, place_inside _ small⟩, fun q mem => ?_⟩
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  have fits : ∀ o ∈ [((18446744073709551608#64 : Word), 8), (24#64, 8)],
      (o.1 + 4104#64).toNat + o.2 ≤ 4216 := by decide
  exact ⟨growRange sp, by simp, growRange_slot o.1 o.2 (fits o own)⟩

/-- The contents are copied to their own block. -/
private theorem growBytes (ses : Session p H lib S base fs) (linked : Linked p base)
    (frame : StackFrame S 4104 112 sp)
    (h : GrowCall p H S fs sp g m back vec out cap rows item ptr c bytes u)
    (site : CallSite sp fs (growing out vec (array + word (24 * rows.length)) array rows.length)
      (growEntry + 206) v) (some : array ≠ 0) (nonnull : v.regs 0 ≠ 0) (pos : bytes.length ≠ 0)
    (work : HeapWork H S base v.mem ((v.regs 0, bytes.length) ::
      (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)) k)
    (trail : HeapTrail H [growRange sp] u.mem v.mem
      [(v.regs 0, bytes.length), (array, 24 * grown rows.length)])
    (itemAt : readLE v.mem (sp + 8#64) 8 = item)
    (size : readLE v.mem (sp + 24#64) 8 = word bytes.length)
    (capAt : readLE v.mem (sp + 16#64) 8 = word (grown rows.length))
    (saved : Slots v.mem sp (growSaved g guard back))
    (next : ∀ t a, GrowFilled H S base u.mem fs sp g guard back vec out cap rows bytes mine k
      array a t → Served p lib post t) : Served p lib post v := by
  have room := frame.room ses (by decide)
  have small : rows.length ≤ 1024 := h.full.trans_le h.small
  have short := h.short
  have mem1 : (array, 24 * grown rows.length) ∈ (v.regs 0, bytes.length) ::
    (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  have mem0 : (v.regs 0, bytes.length) ∈ (v.regs 0, bytes.length) ::
    (array, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine) := by simp
  have place := place_inside (array := array) _ small
  have write : UserSpan p.writable (array + word (24 * rows.length)) 24 :=
    ses.writable work (r := (_, 24)) ⟨_, List.mem_cons_of_mem _ mem1, place⟩
      (by decide : 24 < 2 ^ 47)
  have into : UserSpan p.writable (v.regs 0) bytes.length :=
    ses.writable work (r := (_, _)) ⟨_, List.mem_cons_of_mem _ mem0, .refl⟩
      (by dsimp only; omega)
  have far : Apart (growRange sp) (array + word (24 * rows.length), 24) :=
    ((work.away _ mem1).symm.mono frame.inside).mono_right place
  have source := h.source_kept trail.keeps
  have code := linked.work ses work
  have apartBytes : Apart (v.regs 0, bytes.length) (ptr, bytes.length) :=
    trail.apart List.mem_cons_self h.contentsOwned (List.forall_mem_singleton.mpr
      (h.contentsClear _ List.mem_cons_self))
  have apartArray : Apart (array, 24 * grown rows.length) (ptr, bytes.length) :=
    trail.apart (by simp) h.contentsOwned (List.forall_mem_singleton.mpr
      (h.contentsClear _ List.mem_cons_self))
  obtain ⟨pcV, r, f, mV, fsV⟩ := v
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, keep, first, stop, rest⟩ := growPlace (f := f) code room top kept rfl
    itemAt size write far.reads h.header source.1 source.2.1 (by omega) short
    (by simpa using h.contents.field 0 1 (by omega)) (by simpa using into.field 0 1 (by omega))
  have dfT := path.direction.trans df
  refine .code path ?_
  have fits : ∀ o ∈ [((18446744073709551608#64 : Word), 8), (8#64, 8)],
      (o.1 + 4104#64).toNat + o.2 ≤ 4216 := by decide
  have inside : ∀ q ∈ copyRanges sp (array + word (24 * rows.length)),
      ∃ z ∈ S :: (r 0, bytes.length) :: (array, 24 * grown rows.length) ::
        (stackBlocks out cap rows ++ mine), Part q z :=
    List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_of_mem _ mem1, place⟩,
      fun q mem => ⟨S, List.mem_cons_self, frame.slots fits q mem⟩⟩
  have workH := work.changes keep inside
  have trailH := trail.changes keep (fun q mem => work.owned (inside q mem))
    (List.forall_mem_cons.mpr ⟨⟨_, by simp, place⟩, fun q mem => by
      obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact ⟨growRange sp, by simp, growRange_slot o.1 o.2 (fits o own)⟩⟩)
  have clear (o : Word) (n : Nat) (fit : (o + 4104#64).toNat + n ≤ 4216)
      (gap : ∀ q ∈ [((18446744073709551608#64 : Word), 8), (8#64, 8)], SlotsApart q (o, n)) :
      Clear (copyRanges sp (array + word (24 * rows.length))) (sp + o) n :=
    Clear.apart (r := (sp + o, n)) (List.forall_mem_cons.mpr
      ⟨((work.away _ mem1).mono place).mono_right (frame.slot o n fit),
        fun q mem => spots_apart (zs := [(o, n)]) (by simpa using gap) q mem _ (by simp [spots])⟩)
  have capH := (keep.read (clear 16#64 8 (by decide) (by decide))).trans capAt
  have savedH := saved.changes keep (clear 40#64 72 (by decide) (by decide)) (by simp [growSaved])
  have dataH := (h.source_kept trailH.keeps).2.2
  by_cases single : bytes.length = 1
  · rw [ite_eq_left single] at rest
    obtain ⟨pc1, top1, tls1, kept1, block, count, mem⟩ := rest
    refine next t (r 0) (growDone frame small workH trailH capH savedH first stop ?_
      ⟨pc1, top1, kept1, tls1, dfT⟩ block count ?_ pos nonnull some)
    · rw [mem]
      exact .store List.mem_cons_self (off := 0) (by omega) (by simp) _ _
    · rw [single] at dataH ⊢
      rw [← dataH, mem, slice_one, slice_one]
      congr 2
      simp [storeLE, readLE]
  rw [ite_eq_right single] at rest
  obtain ⟨call, dst, src, count, spill⟩ := rest
  have links : ∀ o ∈ [((18446744073709551608#64 : Word), 8)],
      (o.1 + BitVec.ofNat 64 4104).toNat + o.2 ≤ 4104 + 112 := by decide
  have keepT := call.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
  have workT := frame.changes workH keepT links
  have trailT := trailH.changes keepT (frame.owned workH links) (fun q mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp own
    exact ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩)
  refine copyBlock ses frame (by decide) (by decide) call dfT (by decide) workT (by omega) dst src
    count ⟨_, mem0, .refl⟩ h.contents h.contentsAway fun w siteW result keepW bytesW workW => ?_
  have keepAll : Changes [(r 0, bytes.length), growLow sp] heap w.mem := by
    refine (keepT.parts fun q mem => ?_).trans (keepW.parts ?_)
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      obtain rfl := List.mem_singleton.mp own
      exact ⟨growLow sp, by simp, Part.offsets (by decide)⟩
    · exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩,
        List.forall_mem_singleton.mpr ⟨growLow sp, by simp, Part.offsets (by decide)⟩⟩
  have gapLow : SlotsApart (18446744073709547512#64, 4104) (8#64, 8) := by decide
  have spillW : readLE w.mem (sp + 8#64) 8 = word bytes.length := by
    refine (keepAll.read (Clear.apart (r := (sp + 8#64, 8)) (List.forall_mem_cons.mpr
      ⟨(work.away _ mem0).mono_right (frame.slot _ _ (by decide)),
        List.forall_mem_singleton.mpr gapLow.spots⟩))).trans spill
  have codeW := linked.work ses workW
  have dataW := bytesW.trans (h.source_kept trailT.keeps).2.2
  obtain ⟨pcW, rW, fW, mW, fsW⟩ := w
  obtain ⟨pc2, top2, kept2, tls2, df2⟩ := siteW
  dsimp only at *
  subst pc2 tls2
  obtain ⟨-, z, path2, pc3, top3, tls3, kept3, block, len, mem⟩ :=
    growCopied (f := fW) codeW room top2 kept2 result spillW
  refine .code path2 (next z (r 0) (growDone frame small workH trailH capH savedH first stop
    (mem ▸ keepAll) ⟨pc3, top3, kept3, tls3, path2.direction.trans df2⟩ block len
    (mem ▸ dataW) pos nonnull some))

/-- From the first storage call to the complete element. -/
theorem growFill (ses : Session p H lib S base fs) (linked : Linked p base)
    (frame : StackFrame S 4104 112 sp)
    (h : GrowCall p H S fs sp g m back vec out cap rows item ptr c bytes u)
    (site : CallSite sp fs (growing out vec (word (24 * rows.length)) (g 15) rows.length)
      (growEntry + 540) v) (some : v.regs 0 ≠ 0)
    (work : HeapWork H S base v.mem
      ((v.regs 0, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine)) (k + 1))
    (trail : HeapTrail H [growRange sp] u.mem v.mem [(v.regs 0, 24 * grown rows.length)])
    (itemAt : readLE v.mem (sp + 8#64) 8 = item)
    (capAt : readLE v.mem (sp + 16#64) 8 = word (grown rows.length))
    (saved : Slots v.mem sp (growSaved g guard back))
    (next : ∀ t array a, GrowFilled H S base u.mem fs sp g guard back vec out cap rows bytes mine k
      array a t → Served p lib post t) : Served p lib post v := by
  have room := frame.room ses (by decide)
  have small : rows.length ≤ 1024 := h.full.trans_le h.small
  have place := place_inside (array := v.regs 0) _ small
  have write : UserSpan p.writable (v.regs 0 + word (24 * rows.length)) 24 :=
    ses.writable work (r := (_, 24)) ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, place⟩
      (by decide : 24 < 2 ^ 47)
  have far : Apart (growRange sp) (v.regs 0 + word (24 * rows.length), 24) :=
    ((work.away _ List.mem_cons_self).symm.mono frame.inside).mono_right place
  have gap : Apart (v.regs 0 + word (24 * rows.length), 24) (item, 24) :=
    (trail.apart List.mem_cons_self h.headerOwned (List.forall_mem_singleton.mpr
      (h.headerClear _ List.mem_cons_self))).mono place
  have source := h.source_kept trail.keeps
  have code := linked.work ses work
  obtain ⟨pcV, r, f, mV, fsV⟩ := v
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, keep, rest⟩ := growItem (f := f) code room top kept rfl
    (BitVec.add_comm _ _) itemAt write far.reads h.header
    (gap.mono_right (Part.head (k := 16) (by decide))).reads source.1 source.2.1 h.short
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases none : bytes = []
  · subst none
    rw [List.length_nil, ite_eq_left rfl] at rest
    obtain ⟨pc1, top1, tls1, kept1, block, size, first, stop⟩ := rest
    have at_ : CallSite sp fsV (growing out vec (r 0 + word (24 * rows.length)) (r 0) rows.length)
        (growEntry + 280) t := ⟨pc1, top1, kept1, tls1, dfT⟩
    exact next t (r 0) 0 (growNull frame small work trail capAt saved keep
      at_ block size first stop some)
  rw [ite_eq_right (by simpa using none)] at rest
  obtain ⟨call, arg, size⟩ := rest
  have fits : ∀ o ∈ [((18446744073709551608#64 : Word), 8), (24#64, 8)],
      (o.1 + 4104#64).toNat + o.2 ≤ 4216 := by decide
  have mem1 := List.mem_cons_self (a := (r 0, 24 * grown rows.length))
    (l := stackBlocks out cap rows ++ mine)
  have inside : ∀ q ∈ itemRanges sp (r 0 + word (24 * rows.length)),
      ∃ z ∈ S :: (r 0, 24 * grown rows.length) :: (stackBlocks out cap rows ++ mine), Part q z :=
    List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_of_mem _ mem1, place⟩,
      fun q mem => ⟨S, List.mem_cons_self, frame.slots fits q mem⟩⟩
  have work1 := work.changes keep inside
  have trail1 := trail.changes keep (fun q mem => work.owned (inside q mem))
    (List.forall_mem_cons.mpr ⟨⟨_, by simp, place⟩, fun q mem => by
      obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact ⟨growRange sp, by simp, growRange_slot o.1 o.2 (fits o own)⟩⟩)
  have clear (o : Word) (n : Nat) (fit : (o + 4104#64).toNat + n ≤ 4216)
      (gap : ∀ q ∈ [((18446744073709551608#64 : Word), 8), (24#64, 8)], SlotsApart q (o, n)) :
      Clear (itemRanges sp (r 0 + word (24 * rows.length))) (sp + o) n :=
    Clear.apart (r := (sp + o, n)) (List.forall_mem_cons.mpr
      ⟨((work.away _ mem1).mono place).mono_right (frame.slot o n fit),
        fun q mem => spots_apart (zs := [(o, n)]) (by simpa using gap) q mem _ (by simp [spots])⟩)
  have item1 := (keep.read (clear 8#64 8 (by decide) (by decide))).trans itemAt
  have cap1 := (keep.read (clear 16#64 8 (by decide) (by decide))).trans capAt
  have saved1 := saved.changes keep (clear 40#64 72 (by decide) (by decide)) (by simp [growSaved])
  have pos : bytes.length ≠ 0 := by simpa using none
  have short := h.short
  refine createBlock ses frame (by decide) (by decide) call dfT (by decide) work1 trail1
    ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩ arg (by omega)
    (by unfold heapLimit; omega) fun w siteW nonnull keepW workW trailW => ?_
  have same (o : Word) (n : Nat) (fit : (o + 4104#64).toNat + n ≤ 4216)
      (far : SlotsApart (18446744073709547512#64, 4096) (o, n)) :=
    grow_slots frame work1 o n fit (callRange_far o n far)
  have read (o : Word) (fit : (o + 4104#64).toNat + 8 ≤ 4216)
      (far : SlotsApart (18446744073709547512#64, 4096) (o, 8)) :
      readLE w.mem (sp + o) 8 = readLE t.mem (sp + o) 8 :=
    keepW.read (same o 8 fit far).1 (same o 8 fit far).2
  have own := same 40#64 72 (by decide) (by decide)
  exact growBytes ses linked frame h siteW some nonnull pos workW trailW
    ((read _ (by decide) (by decide)).trans item1) ((read _ (by decide) (by decide)).trans size)
    ((read _ (by decide) (by decide)).trans cap1)
    (saved1.keeps keepW own.1 own.2 (by simp [growSaved])) fun t a => next t (r 0) a

end BtcLean.Impl.ISA.X86.Interpreter
