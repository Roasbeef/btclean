import BtcLean.Impl.ISA.RV64.CoreTaprootEntry
import BtcLean.Impl.ISA.RV64.CoreTaprootEnterCode
import BtcLean.Impl.ISA.RV64.CoreTaprootItemsCode

/-!
  # The start of VerifyWitnessProgram for Taproot on RV64

  Checked claims:
  * The arguments are in registers, the local script is empty and every field
    of the execution data is marked as unset.
  * With the TAPROOT flag, a program of 32 bytes outside P2SH leads to the
    Taproot rules. Without the flag the function accepts the witness.
  * An empty witness is an error.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendError)
open CoreEval (Regs)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The marks of the execution data, all unset. -/
def execCells : List (Word × Nat × Word) :=
  [(552#64, 1, 0), (585#64, 1, 0), (592#64, 1, 0), (626#64, 1, 0), (672#64, 1, 0)]

/-- The local variables at the choice of the rules: the marks, the size
field of the empty script and those that never change. -/
def startCells (C : ProgramCall) : List (Word × Nat × Word) :=
  execCells ++ (176#64, 8, 0) :: C.cells

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {vec src back o : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k : Nat} {rows : List StackRow} {u : State} {post : State → Prop}
  {vals : List (Word × Nat × Word)} {regs : List (Nat × Word)}

/-- The cells are above the stack of the storage calls. -/
theorem start_clear : Clearance programShape (startCells C) := by
  simp only [Clearance, startCells, execCells, ProgramCall.cells, cellSlots, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]
  decide

/-- memset clears 32 bytes of the execution data. -/
private theorem clears (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p))
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem vals [])
    (pc : u.pc = coreRV64MemsetPLTBase) (link : u.regs 1 = back) (even : back.toNat % 2 = 0)
    (dst : u.regs 10 = C.sp + o) (count : u.regs 12 = 32) (place : o ∈ [(553 : Word), 594])
    (hold : Regs regs u.regs) (own : ∀ v ∈ regs, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp))
    (top : u.regs 2 = C.sp) (gap : ∀ z ∈ cellSlots vals, SlotsApart (o, 32) z)
    (clear : Clearance programShape vals)
    (next : ∀ v, VerifySite regs back v →
      FrameState H S base start programShape C.sp C.rest mine k v.mem vals [] →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have slot : programShape.Fits [(o, 32)] ∧ SlotsApart (18446744073709547520#64, 4096) (o, 32) ∧
      (o, 32) ∈ [((553#64 : Word), 32), (594#64, 32)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at place
    rcases place with rfl | rfl <;> decide
  have wide : (u.regs 12).toNat = 32 := congrArg BitVec.toNat count
  have fit : programShape.Fits [((18446744073709547520#64 : Word), 4096), (o, 32)] :=
    List.forall_mem_cons.mpr ⟨by decide, slot.1⟩
  refine h.sha (s := .fill) cover fixed ⟨pc, rfl, link, top, fun _ _ => rfl⟩ even ⟨?_, ?_⟩
    fun v site keep _ => next v ⟨site.pc, returnRegs hold site own⟩ ?_
  · rw [dst, wide]
    exact fixed.room.own o 32 (slot.1 (o, 32) (List.mem_singleton_self _))
  · rw [dst, wide, CoreSha.Below, call_below top]
    exact (slot.2.1.spots (sp := C.sp) (s := (o, 32))).reads
  · have keep : Changes ([] ++ spots C.sp [(18446744073709547520#64, 4096), (o, 32)]) u.mem
        v.mem := by
      have := keep
      rw [CoreSha.Service.writes, call_below top, dst, wide] at this
      exact this
    refine h.store fixed keep (by simp) fit (fun q mem z inside => ?_) clear.fits
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact (clear z inside).1
    · exact gap z inside

/-- New cells join the list. -/
private theorem addCells {m : Memory} {more : List (Word × Nat × Word)}
    {blocks : List (Word × Nat)}
    (h : FrameState H S base start programShape C.sp C.rest mine k m vals blocks)
    (new : Cells m C.sp more) :
    FrameState H S base start programShape C.sp C.rest mine k m (more ++ vals) blocks :=
  { h with cells := fun v mem => (List.mem_append.mp mem).elim (new v) (h.cells v) }

/-- The cells after the prologue. -/
def enteredCells (C : ProgramCall) : List (Word × Nat × Word) :=
  (552#64, 1, 0) :: (176#64, 8, 0) :: C.cells

/-- The cells after the second part of the prologue. -/
def middleCells (C : ProgramCall) : List (Word × Nat × Word) :=
  [(585#64, 1, 0), (592#64, 1, 0)] ++ enteredCells C

/-- Decide a fact about the slots of the cells. -/
local macro "cells_decide" : tactic => `(tactic| (simp only [Clearance, lastSlots,
  middleSlots, middleCells, enteredCells, ProgramCall.cells, cellSlots, List.map_cons,
  List.map_nil, List.cons_append, List.nil_append]; decide))

/-- The function saves its arguments and chooses the rules. -/
theorem begin (world : ProgramSetting p H lib S base u.mem C)
    (cover : lib.Covers (CoreSha.library p)) (input : WitnessInput p H S base vec src rows)
    (entry : Entry p H S base C vec mine k u) (size : C.hash.length = 32)
    (next : ∀ v, VerifySite (C.tap vec src rows.length) (programEntry +
        (if C.flags &&& 131072#64 = 0 then 402 else 870)) v →
      FrameState H S base u.mem programShape C.sp C.rest mine k v.mem (startCells C) [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨entry, version, bare⟩ := entry
  have linked := world.linked.work fixed.ses entry.work
  have seen := world.seen entry.work
  have few := input.items.few
  have first := (entry.work.read (input.own.head 8 (by decide))
    (input.away.heads le_rfl (by decide))).trans input.first
  have last := (entry.work.read (input.own.field 8 8 (by decide))
    (input.away.reads.field 8 8 (by norm_num))).trans input.last
  have away := (input.away.mono fixed.frame.inside).reads
  have ratio := world.third
  have state : FrameState H S base u.mem programShape C.sp C.rest mine k u.mem [] [] :=
    .begin (by simp [Cells]) entry.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, link, top, saved, r10, -, r12, r13, r14, r15, work⟩ := entry
  dsimp only at *
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at pc link top r10 r12 r13 r14 r15
  have saved : ∀ j ∈ CoreSha.saved, r j = C.g j := fun j mem => by
    have := saved j mem
    have other : j ≠ 11 := by
      rintro rfl
      revert mem
      decide
    simpa [put_apply, other] using this
  subst pc
  obtain ⟨t, path, pcT, linkT, dst, -, count, regs, keep, cells⟩ := tapEnter linked fixed.room
    top saved link seen r10 version r12 r13 r14 r15 bare input.read input.even away first last
    few (ratio.now work) ratio.read (ratio.away.mono fixed.frame.inside).reads
  have h1 : FrameState H S base m programShape C.sp C.rest mine k t.mem (enteredCells C) [] :=
    state.changes (rs := []) (os := prologueSlots) fixed keep (by simp) (by decide) cells
  have topT := (groundRegs (headRegs (headRegs (headRegs regs)))).1
  refine .code path (clears world cover h1 pcT linkT (by decide) dst count (by decide) regs
    tapOpeningOwn topT (by cells_decide)
    (by cells_decide) fun v site h2 => ?_)
  have linked := world.linked.work fixed.ses h2.work
  obtain ⟨pcU, r', m'⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, linkT, dst, -, count, regs, keep, c585, c592⟩ :=
    tapAgain linked fixed.room regs
  have h3 := h2.store (rs := []) (os := middleSlots) fixed keep (by simp) (by decide)
    (by cells_decide)
    (by cells_decide)
  have h4 : FrameState H S base m programShape C.sp C.rest mine k t.mem (middleCells C) [] :=
    addCells h3 (more := [(585#64, 1, 0), (592#64, 1, 0)]) (by
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨c585, c592⟩)
  have topT := (groundRegs (headRegs (headRegs (headRegs regs)))).1
  refine .code path (clears world cover h4 pcT linkT (by decide) dst count (by decide) regs
    tapOpeningOwn topT (by cells_decide)
    (by cells_decide)
    fun v site h5 => ?_)
  have linked := world.linked.work fixed.ses h5.work
  obtain ⟨_, trail, -⟩ := h5.trail
  have program := world.program.now trail
  obtain ⟨pcU, r', m'⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regs, keep, c626, c672⟩ := tapKind linked fixed.room regs program.read
    program.even program.first program.last (program.clear _ List.mem_cons_self).reads size
  have h6 := h5.store (rs := []) (os := lastSlots) fixed keep (by simp) (by decide)
    (by cells_decide)
    (by cells_decide)
  refine .code path (next t ⟨pcT, regs⟩ ((addCells h6 (more := [(626#64, 1, 0), (672#64, 1, 0)]) (by
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨c626, c672⟩)).forget fun v mem => ?_))
  simp only [startCells, execCells, middleCells, enteredCells, List.mem_cons, List.cons_append,
    List.nil_append] at mem ⊢
  tauto

/-- Without the TAPROOT flag the function accepts the witness. -/
theorem withoutFlag (world : ProgramSetting p H lib S base u.mem C)
    (cover : lib.Covers (CoreSha.library p)) (input : WitnessInput p H S base vec src rows)
    (entry : Entry p H S base C vec mine k u) (size : C.hash.length = 32)
    (off : C.flags &&& 131072#64 = 0)
    (next : ∀ v, ProgramDone p H S base u.mem C mine k
      (spendValue (.ok () : Except SpendError Unit))
      (spendStatus (.ok () : Except SpendError Unit)) v → Served p lib post v) :
    Served p lib post u := by
  refine begin world cover input entry size fun v site h => ?_
  rw [ite_eq_left off] at site
  have linked := world.linked.work world.fixed.ses h.work
  generalize u.mem = start at *
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regs, same⟩ := tapOff linked regs world.errSome world.stored
  have h' := h.forget (news := C.cells) fun v mem => by
    simp only [startCells, List.mem_append, List.mem_cons]
    tauto
  exact .code path (programExit world ⟨pcT, regs⟩ (storeStatus world h' same)
    (same ▸ status_read (by decide)) next)

/-- A witness without items is an error. -/
theorem emptyWitness (world : ProgramSetting p H lib S base start C)
    (site : VerifySite (C.tap vec src 0) (programEntry + 870) u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C) [])
    (next : ∀ v, ProgramDone p H S base start C mine k 0 38 v → Served p lib post v) :
    Served p lib post u := by
  have linked := world.linked.work world.fixed.ses h.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regs, same⟩ := noItems linked regs world.errSome world.stored
  exact .code path (programFail world ⟨pcT, regs⟩ same (by decide)
    (h.forget fun v mem => by simp only [startCells, List.mem_append, List.mem_cons]; tauto) next)

end BtcLean.Impl.ISA.RV64.CoreTaproot
