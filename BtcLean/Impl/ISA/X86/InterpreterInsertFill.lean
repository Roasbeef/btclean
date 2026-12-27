import BtcLean.Impl.ISA.X86.InterpreterGrowFill
import BtcLean.Impl.ISA.X86.InterpreterInsertFilled
import BtcLean.Impl.ISA.X86.InterpreterInsertion

/-!
  # The larger block and the new element of an insertion on x86-64

  This joins the first three storage calls with the code between them.

  Checked claims:
  * After the calls the routine owns the new outer block and the block of
    the new element, and the old stack has not changed.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {Code : Memory → Prop} {P : InsertPlan} {base start m heap : Memory}
  {fs sp vec out item ptr guard back array a : Word} {mine rs : List (Word × Nat)}
  {vals : List (Word × Word)} {size i n k cap c : Nat} {g : Nat → Word} {u v t : State}
  {rows : List StackRow} {bytes : List UInt8} {post : State → Prop}

/-- The frame is in the range of the function. -/
theorem insertFrame_range : Part (insertFrame sp) (growRange sp) :=
  growRange_slot _ _ (by decide)

/-- It is on the shared stack. -/
theorem insertFrame_inside (frame : StackFrame S 4104 112 sp) : Part (insertFrame sp) S :=
  insertFrame_range.trans frame.inside

/-- The place of the new header is part of the new block. -/
theorem middle_inside (le : i ≤ n) (small : n ≤ 4000256) :
    Part (array + word (24 * i), 24) (array, 24 * grown n) := by
  refine Part.at_ (s := (array, 24 * grown n)) (word (24 * i)) 24 ?_
  rw [Counts.value (by omega)]
  dsimp only [grown]
  omega

/-- Storage calls keep the spilled words. -/
private theorem spilled (frame : StackFrame S 4104 112 sp) (work : HeapWork H S base m mine k)
    (saved : Slots m sp vals) (keep : H.Keeps rs m heap)
    (far : ∀ r ∈ rs, Apart r (sp + 0#64, 112)) (fit : ∀ v ∈ vals, (v.1 - 0#64).toNat + 8 ≤ 112) :
    Slots heap sp vals :=
  have own := grow_slots frame work 0#64 112 (by decide) far
  saved.keeps keep own.1 own.2 fit

/-- The calls of an insertion do not reach its spilled words. -/
private theorem calls_far : ∀ r ∈ [callRange sp], Apart r (sp + 0#64, 112) :=
  callRange_far 0#64 112 (by decide)

/-- The start of a call stays in the frame. -/
private theorem link_frame {q : Nat → Word} {pc ret : Word} (call : Calling sp fs q heap pc ret t) :
    Changes [insertFrame sp] heap t.mem := by
  refine (call.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)).parts ?_
  intro r mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  obtain rfl := List.mem_singleton.mp own
  exact ⟨insertFrame sp, List.mem_cons_self, .offsets (by decide)⟩

/-- Changes to the frame and the new header keep the storage. -/
private theorem insertStep (frame : StackFrame S 4104 112 sp) {blocks news : List (Word × Nat)}
    (work : HeapWork H S base m blocks k) (trail : HeapTrail H [growRange sp] start m news)
    (own : ∃ b ∈ blocks, Part (array + word (24 * i), 24) b)
    (new : ∃ b ∈ news, Part (array + word (24 * i), 24) b)
    (keep : Changes [(array + word (24 * i), 24), insertFrame sp] m heap) :
    HeapWork H S base heap blocks k ∧ HeapTrail H [growRange sp] start heap news := by
  obtain ⟨b, mem, part⟩ := own
  obtain ⟨b', mem', part'⟩ := new
  have inside : ∀ q ∈ [(array + word (24 * i), 24), insertFrame sp],
      ∃ z ∈ S :: blocks, Part q z := List.forall_mem_cons.mpr
    ⟨⟨b, List.mem_cons_of_mem _ mem, part⟩, List.forall_mem_singleton.mpr
      ⟨S, List.mem_cons_self, insertFrame_inside frame⟩⟩
  exact ⟨work.changes keep inside, trail.changes keep (fun q mem => work.owned (inside q mem))
    (List.forall_mem_cons.mpr ⟨⟨b', by simp [mem'], part'⟩, List.forall_mem_singleton.mpr
      ⟨growRange sp, by simp, insertFrame_range⟩⟩)⟩

/-- The contents have their block and their copy. -/
private theorem insertDone (frame : StackFrame S 4104 112 sp) (le : i ≤ n) (small : n ≤ 4000256)
    (work : HeapWork H S base heap ((a, bytes.length) :: (array, 24 * grown n) :: mine) k)
    (trail : HeapTrail H [growRange sp] start heap [(a, bytes.length), (array, 24 * grown n)])
    (saved : Slots t.mem sp P.filledVals) (first : readLE heap (array + word (24 * i)) 8 = a)
    (stop : readLE heap (array + word (24 * i) + 16#64) 8 = a + word bytes.length)
    (keep : Changes [(a, bytes.length), growLow sp] heap t.mem)
    (site : InsertSite P fs sp array a bytes.length t) (df : t.directionFlag = false)
    (data : ShaReply.argument t.mem a (word bytes.length) = bytes) (pos : bytes.length ≠ 0)
    (nonnull : a ≠ 0) (some : array ≠ 0) :
    InsertFilled H P S base start fs sp n i bytes mine k array a t := by
  have low : Part (growLow sp) S := frame.slot _ _ (by decide)
  have mem0 : (a, bytes.length) ∈ (a, bytes.length) :: (array, 24 * grown n) :: mine :=
    List.mem_cons_self
  have mem1 : (array, 24 * grown n) ∈ (a, bytes.length) :: (array, 24 * grown n) :: mine := by simp
  have inside : ∀ q ∈ [(a, bytes.length), growLow sp],
      ∃ z ∈ S :: (a, bytes.length) :: (array, 24 * grown n) :: mine, Part q z :=
    List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_of_mem _ mem0, .refl⟩,
      List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, low⟩⟩
  have clear : Clear [(a, bytes.length), growLow sp] (array + word (24 * i)) 24 :=
    Clear.apart (r := (array + word (24 * i), 24)) (List.forall_mem_cons.mpr
      ⟨((List.pairwise_cons.mp work.apart).1 _ List.mem_cons_self).mono_right
        (middle_inside le small), List.forall_mem_singleton.mpr
        (((work.away _ mem1).mono (middle_inside le small)).mono_right low).symm⟩)
  have clear0 : Clear [(a, bytes.length), growLow sp] (array + word (24 * i)) 8 := by
    simpa using clear.field 0 8 (by decide)
  rw [show [(a, bytes.length), (array, 24 * grown n)] =
    scriptBlocks a bytes.length ++ [(array, 24 * grown n)] by rw [blocks_some pos]; rfl] at trail
  refine ⟨site, df, ?_, ?_, saved, (keep.read clear0).trans first,
    (keep.read (clear.field 16 8 (by decide))).trans stop, data,
    ⟨fun eq => absurd eq pos, fun eq => absurd eq nonnull⟩, some⟩
  · rw [blocks_some pos]
    exact work.changes keep inside
  · refine trail.changes keep (fun q mem => work.owned (inside q mem)) ?_
    refine List.forall_mem_cons.mpr ⟨⟨_, by simp [blocks_some pos], .refl⟩, ?_⟩
    exact List.forall_mem_singleton.mpr ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩

/-- The contents are copied to their own block. -/
private theorem insertBytes (ses : Session p H lib S base fs)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P fs sp vec out item ptr guard back g size i rows.length
      bytes.length) (frame : StackFrame S 4104 112 sp)
    (h : Insertion p H S sp m vec out cap rows i item ptr c bytes)
    (site : CallSite sp fs (P.itemRegs array) P.itemBack v) (some : array ≠ 0)
    (nonnull : v.regs 0 ≠ 0) (pos : bytes.length ≠ 0)
    (work : HeapWork H S base v.mem
      ((v.regs 0, bytes.length) :: (array, 24 * grown rows.length) :: mine) k)
    (trail : HeapTrail H [growRange sp] m v.mem
      [(v.regs 0, bytes.length), (array, 24 * grown rows.length)])
    (saved : Slots v.mem sp P.itemVals)
    (next : ∀ t a, InsertFilled H P S base m fs sp rows.length i bytes mine k array a t →
      Served p lib post t) : Served p lib post v := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have short := h.short
  have fits := code.fits
  simp only [List.forall_mem_append] at fits
  have mem1 : (array, 24 * grown rows.length) ∈
    (v.regs 0, bytes.length) :: (array, 24 * grown rows.length) :: mine := by simp
  have mem0 : (v.regs 0, bytes.length) ∈
    (v.regs 0, bytes.length) :: (array, 24 * grown rows.length) :: mine := by simp
  have place := middle_inside (array := array) h.place small
  have write : UserSpan p.writable (array + word (24 * i)) 24 :=
    ses.writable work (r := (_, 24)) ⟨_, List.mem_cons_of_mem _ mem1, place⟩
      (by decide : 24 < 2 ^ 47)
  have into : UserSpan p.writable (v.regs 0) bytes.length :=
    ses.writable work (r := (_, _)) ⟨_, List.mem_cons_of_mem _ mem0, .refl⟩
      (by dsimp only; omega)
  have far : Apart (growRange sp) (array + word (24 * i), 24) :=
    ((work.away _ mem1).symm.mono frame.inside).mono_right place
  have source := h.source_kept trail.keeps
  have apartBytes : Apart (v.regs 0, bytes.length) (ptr, bytes.length) :=
    trail.apart List.mem_cons_self h.contentsOwned (List.forall_mem_singleton.mpr
      (h.contentsClear _ List.mem_cons_self))
  have codeV := codeW work
  obtain ⟨pcV, r, f, mV, fsV⟩ := v
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, keep, first, stop, rest⟩ := code.copy (f := f) codeV top kept rfl
    saved write far h.header source.1 source.2.1 (by omega)
    (by simpa using h.contents.field 0 1 (by omega)) (by simpa using into.field 0 1 (by omega))
  have dfT := path.direction.trans df
  refine .code path ?_
  obtain ⟨workH, trailH⟩ := insertStep frame work trail ⟨_, mem1, place⟩ ⟨_, by simp, place⟩ keep
  have dataH := (h.source_kept trailH.keeps).2.2
  have spill {out : Memory} {vals : List (Word × Word)} (saved : Slots heap sp vals)
      (keep : Changes [(r 0, bytes.length), growLow sp] heap out)
      (fit : ∀ v ∈ vals, (v.1 - 0#64).toNat + 8 ≤ 112) : Slots out sp vals :=
    saved.changes keep (Clear.apart (r := (sp + 0#64, 112)) (List.forall_mem_cons.mpr
      ⟨(work.away _ mem0).mono_right (frame.slot _ _ (by decide)), List.forall_mem_singleton.mpr
        (show SlotsApart (18446744073709547512#64, 4104) (0#64, 112) by decide).spots⟩)) fit
  by_cases single : bytes.length = 1
  · rw [ite_eq_left single] at rest
    obtain ⟨siteT, savedH, mem⟩ := rest
    have byte : Changes [(r 0, bytes.length), growLow sp] heap t.mem := by
      rw [mem]
      exact .store List.mem_cons_self (off := 0) (by omega) (by simp) _ _
    refine next t (r 0) (insertDone frame h.place small workH trailH
      (spill savedH byte fits.2.2.2) first stop byte siteT dfT ?_ pos nonnull some)
    · rw [single] at dataH ⊢
      rw [← dataH, mem, slice_one, slice_one]
      congr 2
      simp [storeLE, readLE]
  rw [ite_eq_right single] at rest
  obtain ⟨call, dst, src, count, savedH⟩ := rest
  have keepT := call.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
  have workT := frame.changes workH keepT (by decide)
  have trailT := trailH.changes keepT (frame.owned workH (by decide)) (fun q mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp own
    exact ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩)
  refine copyBlock ses frame (by decide) (by decide) call dfT code.user.2.2.1 workT (by omega) dst
    src count ⟨_, mem0, .refl⟩ h.contents h.contentsAway fun w siteW result keepW bytesW workW => ?_
  have keepAll : Changes [(r 0, bytes.length), growLow sp] heap w.mem := by
    refine (keepT.parts fun q mem => ?_).trans (keepW.parts ?_)
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      obtain rfl := List.mem_singleton.mp own
      exact ⟨growLow sp, by simp, Part.offsets (by decide)⟩
    · exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩,
        List.forall_mem_singleton.mpr ⟨growLow sp, by simp, Part.offsets (by decide)⟩⟩
  have savedW := spill savedH keepAll fits.2.2.1
  have codeWW := codeW workW
  have dataW := bytesW.trans (h.source_kept trailT.keeps).2.2
  obtain ⟨pcW, rW, fW, mW, fsW⟩ := w
  obtain ⟨pc2, top2, kept2, tls2, df2⟩ := siteW
  dsimp only at *
  subst pc2 tls2
  obtain ⟨-, z, path2, siteZ, mem, savedZ⟩ := code.copied (f := fW) codeWW top2 kept2 result savedW
  exact .code path2 (next z (r 0) (insertDone frame h.place small workH trailH (mem.symm ▸ savedZ)
    first stop (mem ▸ keepAll) siteZ (path2.direction.trans df2) (mem ▸ dataW) pos nonnull some))

/-- An empty element needs no block. -/
private theorem insertNull (site : InsertSite P fs sp array 0 0 t) (df : t.directionFlag = false)
    (work : HeapWork H S base t.mem ((array, 24 * grown n) :: mine) (k + 1))
    (trail : HeapTrail H [growRange sp] start t.mem [(array, 24 * grown n)])
    (saved : Slots t.mem sp P.filledVals) (first : readLE t.mem (array + word (24 * i)) 8 = 0)
    (stop : readLE t.mem (array + word (24 * i) + 16#64) 8 = 0) (some : array ≠ 0) :
    InsertFilled H P S base start fs sp n i [] mine k array 0 t :=
  ⟨site, df, work.fewer, trail, saved, first, stop, by simp [ShaReply.argument, word], by simp,
    some⟩

/-- From the return of the first request to the complete element. -/
private theorem insertItem (ses : Session p H lib S base fs)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P fs sp vec out item ptr guard back g size i rows.length
      bytes.length) (frame : StackFrame S 4104 112 sp)
    (h : Insertion p H S sp m vec out cap rows i item ptr c bytes)
    (site : CallSite sp fs P.outerRegs P.outerBack v) (some : v.regs 0 ≠ 0)
    (work : HeapWork H S base v.mem ((v.regs 0, 24 * grown rows.length) :: mine) (k + 1))
    (trail : HeapTrail H [growRange sp] m v.mem [(v.regs 0, 24 * grown rows.length)])
    (saved : Slots v.mem sp P.outerVals)
    (next : ∀ t array a, InsertFilled H P S base m fs sp rows.length i bytes mine k array a t →
      Served p lib post t) : Served p lib post v := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have short := h.short
  have fits := code.fits
  simp only [List.forall_mem_append] at fits
  have mem1 : (v.regs 0, 24 * grown rows.length) ∈
    (v.regs 0, 24 * grown rows.length) :: mine := List.mem_cons_self
  have place := middle_inside (array := v.regs 0) h.place small
  have write : UserSpan p.writable (v.regs 0 + word (24 * i)) 24 :=
    ses.writable work (r := (_, 24)) ⟨_, List.mem_cons_of_mem _ mem1, place⟩
      (by decide : 24 < 2 ^ 47)
  have far : Apart (growRange sp) (v.regs 0 + word (24 * i), 24) :=
    ((work.away _ mem1).symm.mono frame.inside).mono_right place
  have source := h.source_kept trail.keeps
  have apartItem : Apart (v.regs 0 + word (24 * i), 24) (item, 24) :=
    (trail.apart List.mem_cons_self h.headerOwned (List.forall_mem_singleton.mpr
      (h.headerClear _ List.mem_cons_self))).mono place
  have codeV := codeW work
  obtain ⟨pcV, r, f, mV, fsV⟩ := v
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, keep, rest⟩ := code.request (f := f) codeV top kept rfl saved write far
    h.header apartItem source.1 source.2.1
  have dfT := path.direction.trans df
  refine .code path ?_
  obtain ⟨workH, trailH⟩ := insertStep frame work trail ⟨_, mem1, place⟩ ⟨_, by simp, place⟩ keep
  by_cases none : bytes = []
  · subst none
    rw [List.length_nil, ite_eq_left rfl] at rest
    obtain ⟨siteT, savedT, first, stop⟩ := rest
    exact next t (r 0) 0 (insertNull siteT dfT workH trailH savedT first stop some)
  have pos : bytes.length ≠ 0 := by simpa using none
  rw [ite_eq_right pos] at rest
  obtain ⟨call, arg, savedT⟩ := rest
  refine createBlock ses frame (by decide) (by decide) call dfT code.user.2.1 workH trailH
    ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩ arg (by omega)
    (by unfold heapLimit; omega) fun w siteW nonnull keepW workW trailW => ?_
  exact insertBytes ses codeW code frame h siteW some nonnull pos workW trailW
    (spilled frame workH savedT keepW calls_far fits.2.1) fun t a => next t (r 0) a

/-- From the first request to the complete element. -/
theorem insertFill (ses : Session p H lib S base fs)
    (codeW : ∀ {heap blocks j}, HeapWork H S base heap blocks j → Code heap)
    (code : InsertCode p Code P fs sp vec out item ptr guard back g size i rows.length
      bytes.length) (frame : StackFrame S 4104 112 sp)
    (h : Insertion p H S sp u.mem vec out cap rows i item ptr c bytes)
    (work : HeapWork H S base u.mem mine (k + 1 + units (24 * grown rows.length)))
    (df : u.directionFlag = false)
    (enter : CheckedArrives p u (fun t => ∃ m0,
      Calling sp fs P.outerRegs m0 (HeapService.new).base P.outerBack t ∧
      t.regs 7 = word (24 * grown rows.length) ∧ Changes [insertFrame sp] u.mem t.mem ∧
      Slots t.mem sp P.outerVals))
    (next : ∀ t array a, InsertFilled H P S base u.mem fs sp rows.length i bytes mine k array a t →
      Served p lib post t) : Served p lib post u := by
  have small : rows.length ≤ 4000256 := h.full.trans_le h.small
  have fits := code.fits
  simp only [List.forall_mem_append] at fits
  have some : 0 < grown rows.length ∧ grown rows.length ≤ 8000512 := by unfold grown; omega
  obtain ⟨-, t, path, _, call, arg, keep, saved⟩ := enter
  have inside : ∀ q ∈ [insertFrame sp], ∃ z ∈ S :: mine, Part q z :=
    List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, insertFrame_inside frame⟩
  have work1 := work.changes keep inside
  have trail1 := (HeapTrail.start (H := H) (rs := [growRange sp]) (m := u.mem)).changes keep
    (fun q mem => work.owned (inside q mem))
    (List.forall_mem_singleton.mpr ⟨growRange sp, by simp, insertFrame_range⟩)
  refine .code path (createBlockLarge ses frame (by decide) (by decide) call
    (path.direction.trans df) code.user.1 work1 trail1
    ⟨growRange sp, by simp, growRange_slot _ _ (by decide)⟩ arg (by omega)
    (by unfold largeLimit; omega) fun v site some keep2 work2 trail2 => ?_)
  exact insertItem ses codeW code frame h site some work2 trail2
    (spilled frame work1 saved keep2 calls_far fits.1) next

end BtcLean.Impl.ISA.X86.Interpreter
