import BtcLean.Impl.ISA.X86.FrameRequest
import BtcLean.Impl.ISA.X86.WitnessProgramCopyCode
import BtcLean.Impl.ISA.X86.WitnessProgramStart

/-!
  # The witness script of a script hash on x86-64

  Checked claims:
  * The last witness item becomes a local script object. A long script has
    a block of its own.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs src q a : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k n cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {code : List UInt8}

/-- The variables during the copy. The script object is still empty. -/
def ProgramCall.empty (C : ProgramCall) : List (Word × Nat × Word) :=
  (140#64, 4, 0) :: C.building

/-- They lie above the stack of the storage calls. -/
private theorem empty_clear : Clearance programShape C.empty := by
  simp only [Clearance, ProgramCall.empty, ProgramCall.building, ProgramCall.cells, cellSlots,
    List.map_cons, List.map_nil]
  decide

/-- The object for the copy has slots of its own. -/
private theorem temp_apart : ∀ o ∈ [((32#64 : Word), 8), (144#64, 32), (172#64, 4), (144#64, 28)],
    ∀ z ∈ cellSlots C.empty, SlotsApart o z := by
  simp only [ProgramCall.empty, ProgramCall.building, ProgramCall.cells, cellSlots,
    List.map_cons, List.map_nil]
  decide

/-- The registers before the bytes are copied to `q`. -/
structure CopySite (C : ProgramCall) (fs src q a : Word) (n cap l : Nat) (u : State) : Prop where
  /-- The registers of the body. -/
  site : ProgramSite C fs (programEntry + 684) u
  /-- The number of witness items. -/
  count : u.regs 12 = word n
  /-- The status pointer. -/
  status : u.regs 13 = C.err
  /-- The witness items. -/
  items : u.regs 14 = src
  /-- The place of the copy. -/
  into : u.regs 0 = q
  /-- The size field of the copy. -/
  field : u.regs 1 = word (sizeField cap l)
  /-- The start of the bytes. -/
  from_ : u.regs 15 = a
  /-- Their end. -/
  stop : u.regs 3 = a + word l
  /-- A short copy is inline. A longer one has a block. -/
  form : (l ≤ 28 ∧ q = C.sp + 144#64 ∧ cap = 0) ∨ (28 < cap ∧ cap = l ∧
    readLE u.mem (C.sp + 144#64) 8 = q ∧ readLE u.mem (C.sp + 152#64) 4 = word cap)

/-- The registers after the copy. -/
structure CopyDone (C : ProgramCall) (fs src : Word) (n : Nat) (u : State) : Prop where
  /-- The registers of the body. -/
  site : ProgramSite C fs (programEntry + 765) u
  /-- The number of witness items. -/
  count : u.regs 12 = word n
  /-- The status pointer. -/
  status : u.regs 13 = C.err
  /-- The witness items. -/
  items : u.regs 14 = src

/-- The bytes are copied and the size is stored. -/
private theorem copyBytes (world : ProgramSetting p H lib S base start fs C)
    (at_ : CopySite C fs src q a n cap code.length u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.empty
      (scriptBlocks q cap))
    (small : code.length ≤ 32768) (read : UserSpan p.readable a code.length)
    (data : ShaReply.argument u.mem a (word code.length) = code)
    (own : H.Owned base a code.length) (away : Apart S (a, code.length))
    (next : ∀ v, CopyDone C fs src n v → HeapScript v.mem (C.sp + 144#64) q cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.empty
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have object : Part (C.sp + 144#64, 32) S :=
    fixed.stacked (os := [(144#64, 32)]) (by decide) _ (by simp [spots])
  have place : (code.length ≤ 28 ∧ q = C.sp + 144#64 ∧ cap = 0) ∨
      (28 < cap ∧ cap = code.length ∧ (q, code.length) ∈ scriptBlocks q cap) := by
    rcases at_.form with inline | ⟨some, rfl, -⟩
    · exact .inl inline
    · exact .inr ⟨some, rfl, by simp [scriptBlocks_some some]⟩
  have inside : ∃ b ∈ S :: (scriptBlocks q cap ++ mine), Part (q, code.length) b := by
    rcases place with ⟨short, rfl, -⟩ | ⟨-, -, mem⟩
    · exact ⟨S, List.mem_cons_self, Part.trans (.head (by omega)) object⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), .refl⟩
  have write : UserSpan p.writable q code.length :=
    fixed.ses.writable h.work (r := (q, code.length)) inside (lt_of_le_of_lt small (by decide))
  have apart : Apart (q, code.length) (a, code.length) := by
    rcases place with ⟨short, rfl, -⟩ | ⟨-, -, mem⟩
    · exact away.mono (Part.trans (.head (by omega)) object)
    · exact h.work.foreign (r := (a, code.length)) own (List.mem_append_left _ mem)
  have miss {o : Word} {w : Nat} (fit : programShape.Fits [(o, w)])
      (gap : SlotsApart (144#64, 28) (o, w)) : Apart (q, code.length) (C.sp + o, w) := by
    rcases place with ⟨short, rfl, -⟩ | ⟨-, -, mem⟩
    · exact (SlotsApart.spots (r := (144#64, 28)) (s := (o, w)) gap).mono (.head short)
    · exact (h.away (fixed.stacked fit _ (by simp [spots])) _ mem).symm
  obtain ⟨site, count, status, items, into, field, from_, stop, form⟩ := at_
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, kept, copied⟩ := itemFill (f := f) (fs := fsV) linked fixed.room
    frame stop from_ into small (h.cells (56#64, 8, C.program) (by simp [ProgramCall.empty,
      ProgramCall.building])) (h.cells _ List.mem_cons_self) read write apart
    (miss (by decide) (by decide)) (miss (by decide) (by decide))
  have k5 := (kept 5 (by simp)).trans frame
  rw [field] at copied
  -- The state after the store of the size.
  have h1 := h.store (rs := []) (os := [(172#64, 4)]) fixed
    (show Changes ([] ++ spots C.sp [(172#64, 4)]) m (storeLE 4 m (C.sp + 172#64)
      (word (sizeField cap code.length))) from StackReads.spot .refl _ (by decide)) (by simp)
    (by decide) (List.forall_mem_singleton.mpr (temp_apart _ (by simp))) empty_clear.fits
  have low : ((word (sizeField cap code.length)).truncate 32).zeroExtend 64 =
      word (sizeField cap code.length) := by
    refine Counts.low ?_
    unfold sizeField
    split <;> omega
  have sizeT : readLE t.mem (C.sp + 144#64 + 28#64) 4 = word (sizeField cap code.length) := by
    rw [BitVec.add_assoc]
    exact (copied.changes.read (.single (miss (o := 172#64) (w := 4) (by decide)
      (by decide)).reads)).trans ((StackReads.four ..).trans low)
  have dataT : ShaReply.argument t.mem q (word code.length) = code := by
    refine (copied.argument (by omega)).trans ((Changes.argument (storeLE_changes (n := 4))
      ?_).trans data)
    rw [Counts.value (by omega)]
    refine .single ((away.mono ?_).reads)
    exact fixed.stacked (os := [(172#64, 4)]) (by decide) _ (by simp [spots])
  have done : CopyDone C fsV src n t := ⟨⟨pcT, tlsT, path.direction.trans df,
    (kept 4 (by simp)).trans top, k5⟩, (kept 12 (by simp)).trans count,
    (kept 13 (by simp)).trans status, (kept 14 (by simp)).trans items⟩
  refine .code path (next t done ?_ ?_)
  · rcases form with ⟨short, rfl, rfl⟩ | ⟨some, rfl, ptr, room⟩
    · exact ⟨.inl ⟨short, rfl, rfl, sizeT⟩, dataT⟩
    · have far {o : Word} {w : Nat} (fit : programShape.Fits [(o, w)]) :
          Clear [(q, code.length)] (C.sp + o) w :=
        .single (h.away (fixed.stacked fit (C.sp + o, w) (by simp [spots])) _ (by
          simp [scriptBlocks_some some])).symm.reads
      refine ⟨.inr ⟨some, sizeT.trans (by rw [sizeField, ite_eq_right (by omega)]), ?_, ?_, le_rfl,
        by omega⟩, dataT⟩
      · refine (copied.changes.read (far (by decide))).trans ?_
        stack_reads
        exact ptr
      · rw [BitVec.add_assoc]
        refine (copied.changes.read (far (by decide))).trans ?_
        stack_reads
        exact room
  · rcases place with ⟨short, rfl, rfl⟩ | ⟨some, rfl, mem⟩
    · have wide : Changes ([] ++ spots C.sp [(144#64, 28)]) (storeLE 4 m (C.sp + 172#64)
          (word (sizeField 0 code.length))) t.mem := copied.changes.parts
        (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, .head short⟩)
      exact h1.store (rs := []) (os := [(144#64, 28)]) fixed wide (by simp) (by decide)
        (List.forall_mem_singleton.mpr (temp_apart _ (by simp))) empty_clear.fits
    · exact h1.store (rs := [(q, code.length)]) (os := []) fixed (by simpa [spots] using
        copied.changes) (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ mem, .refl⟩)
        (by simp) (by simp) empty_clear.fits

/-- The last witness item is copied into a local object. -/
theorem programCopy (world : ProgramSetting p H lib S base start fs C)
    (input : RowsInput H p.readable S base src rows) (last : n < rows.length)
    (count : rows.length = n + 1) (kind : ProgramKind C src rows.length u)
    (site : ProgramSite C fs (programEntry + 368) u)
    (script : HeapScript u.mem (C.sp + 112#64) (C.sp + 112#64) 0 [])
    (h : FrameState H S base start programShape C.sp C.rest mine (k + 1) u.mem C.building [])
    (next : ∀ v q cap, CopyDone C fs src rows.length v →
      HeapScript v.mem (C.sp + 144#64) q cap rows[n].bytes →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.empty
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have few := input.few
  have now := input.now h.work last
  have small := now.small
  have h0 : FrameState H S base start programShape C.sp C.rest mine (k + 1) u.mem C.empty [] :=
    { h with cells := List.forall_mem_cons.mpr ⟨by
        have := script.field
        rwa [BitVec.add_assoc] at this, h.cells⟩ }
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame⟩ := site
  obtain ⟨r0, -, r12, r13, r14, -, -⟩ := kind
  dsimp only at *
  subst pc tls
  have end_ : r 14 + (r 0 + 18446744073709551592#64) = src + word (24 * n) := by
    rw [r14, r0, count, Nat.mul_add_one, ← Counts.add, BitVec.add_assoc (word (24 * n)),
      show (word 24 + 18446744073709551592#64 : Word) = 0#64 by decide, BitVec.add_zero]
  obtain ⟨-, t, path, heap, keep, rest⟩ := lastItem (f := f) (fs := fsV) linked fixed.room top
    frame r12 (by omega) (by omega) end_ (now.read.head 16 (by decide)) now.first now.last small
  have h1 := h0.store (rs := []) (os := [(32#64, 8), (144#64, 32)]) fixed keep (by simp)
    (by decide) (fun o mem => temp_apart o (by simp at mem ⊢; tauto)) empty_clear.fits
  have dfT := path.direction.trans df
  have mem := List.getElem_mem last
  refine .code path ?_
  by_cases short : rows[n].bytes.length ≤ 28
  · rw [ite_eq_left short] at rest
    obtain ⟨pcT, tlsT, r1, r3, r15, kept, memT⟩ := rest
    rw [← memT] at h1
    obtain ⟨pcU, r', f', m', fsV⟩ := t
    dsimp only at *
    subst pcT tlsT
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true] at kept
    obtain ⟨k4, k5, k12, k13, k14⟩ := kept
    obtain ⟨-, w, path', pcW, tlsW, r0', regs, memW⟩ := itemInline (f := f') (fs := fsV)
      (world.linked.work fixed.ses h1.work) (k5.trans frame)
    have h2 := h1.fewer (j := 1)
    rw [← memW] at h2
    refine .code path' (copyBytes (q := C.sp + 144#64) (cap := 0) world ⟨⟨pcW, tlsW,
      path'.direction.trans dfT, (regs 4 (by decide)).trans (k4.trans top),
      (regs 5 (by decide)).trans (k5.trans frame)⟩, (regs 12 (by decide)).trans (k12.trans r12),
      (regs 13 (by decide)).trans (k13.trans r13), (regs 14 (by decide)).trans (k14.trans r14),
      r0', (regs 1 (by decide)).trans r1, (regs 15 (by decide)).trans r15,
      (regs 3 (by decide)).trans r3, .inl ⟨short, rfl, rfl⟩⟩ h2 small now.source
      (input.now h2.work last).data (input.rowOwned _ mem) (input.rowAway _ mem)
      fun v done script h => next v _ _ done script h)
  · rw [ite_eq_right short] at rest
    obtain ⟨call, r7, size⟩ := rest
    have above : Clearance programShape ((32#64, 8, word rows[n].bytes.length) :: C.empty) := by
      simp only [Clearance, ProgramCall.empty, ProgramCall.building, ProgramCall.cells, cellSlots,
        List.map_cons, List.map_nil]
      decide
    have h2 : FrameState H S base start programShape C.sp C.rest mine (k + 1) heap
        ((32#64, 8, word rows[n].bytes.length) :: C.empty) [] :=
      { h1 with cells := List.forall_mem_cons.mpr ⟨size, h1.cells⟩ }
    refine (h2.call fixed above call).request fixed above call dfT (by decide) r7 (by omega)
      (small.trans (by decide)) fun v at_ some h3 => ?_
    obtain ⟨pcU, r', f', m', fsV⟩ := v
    obtain ⟨pcV, topV, kept, tlsV, dfV⟩ := at_
    dsimp only at *
    subst pcV tlsV
    rw [calleeSaved_all] at kept
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
    obtain ⟨k3, k5, k12, k13, k14, k15⟩ := kept
    obtain ⟨-, w, path', pcW, tlsW, r1, regs, keepW, cells⟩ := itemGranted (f := f') (fs := fsV)
      (world.linked.work fixed.ses h3.work) fixed.room (k5.trans frame) some rfl
      (h3.cells _ List.mem_cons_self) small
    have h4 := (h3.forget (news := C.empty) fun v mem => List.mem_cons_of_mem _ mem).store
      (rs := []) (os := [(144#64, 32)]) fixed (keepW.parts (List.forall_mem_singleton.mpr
        ⟨(C.sp + 144#64, 32), by simp [spots], .head (by decide)⟩)) (by simp) (by decide)
      (List.forall_mem_singleton.mpr (temp_apart _ (by simp))) empty_clear.fits
    have large : 28 < rows[n].bytes.length := by omega
    rw [← scriptBlocks_some large] at h4
    exact .code path' (copyBytes (code := rows[n].bytes) world ⟨⟨pcW, tlsW,
      path'.direction.trans dfV,
      (regs 4 (by decide) (by decide)).trans topV,
      (regs 5 (by decide) (by decide)).trans (k5.trans frame)⟩,
      (regs 12 (by decide) (by decide)).trans (k12.trans r12),
      (regs 13 (by decide) (by decide)).trans (k13.trans r13),
      (regs 14 (by decide) (by decide)).trans (k14.trans r14),
      regs 0 (by decide) (by decide), r1.trans (by rw [sizeField, ite_eq_right (by omega)]),
      (regs 15 (by decide) (by decide)).trans k15, (regs 3 (by decide) (by decide)).trans k3,
      .inr ⟨large, rfl, cells _ List.mem_cons_self, cells (152#64, 4, word rows[n].bytes.length)
        (by simp)⟩⟩ h4 small now.source
      (input.now h4.work last).data (input.rowOwned _ mem) (input.rowAway _ mem)
      fun v done script h => next v _ _ done script h)

end BtcLean.Impl.ISA.X86.Witness
