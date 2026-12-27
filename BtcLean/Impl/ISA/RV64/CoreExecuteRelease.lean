import BtcLean.Impl.ISA.RV64.CoreExecuteInterpret
import BtcLean.Impl.ISA.RV64.CoreFrameRelease

/-!
  # ExecuteWitnessScript releases its stack and returns on RV64

  Whatever the result is, the function releases the elements of its script
  stack, their outer block and its frame.

  Checked claims:
  * All blocks of the function go back.
  * The caller reads the status that was stored before the release.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked
open StackBlock (spots)

/-- The state of the caller after ExecuteWitnessScript. -/
structure ExecuteDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (C : ExecuteCall) (mine : List (Word × Nat)) (k : Nat)
    (value status : Word) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (C.sp + 176#64) C.g C.back v
  /-- The return value. -/
  value : v.regs 10 = value
  /-- The status word. -/
  status : readLE v.mem C.err 4 = status
  /-- The storage. -/
  work : HeapWork H S base v.mem mine k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H (executeShape.range C.sp :: C.rest) start v.mem news

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out stop value status a : Word} {C : ExecuteCall}
  {mine others : List (Word × Nat)} {k cap i : Nat} {rows : List StackRow}
  {u : State} {post : State → Prop}

/-- The epilogue in terms of the caller's state. -/
private theorem leaves (world : ExecuteSetting p H lib S base start C)
    (site : VerifySite (C.closed value) (executeEntry + 312) u)
    (state : FrameState H S base start executeShape C.sp C.rest mine k u.mem
      (C.opened out cap) [])
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ExecuteDone p H S base start C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses state.work
  have seen := fixed.frame.seen fixed.ses state.work
  rw [world.guard] at seen
  have cells : Cells u.mem C.sp C.cells := fun v mem =>
    state.cells v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, siteT, valueT, memT⟩ := executeLeave linked fixed.room hold seen cells world.back
  obtain ⟨news, trail, -⟩ := state.trail
  exact .code path (next t ⟨siteT, valueT, memT.symm ▸ code, memT.symm ▸ state.work,
    news, memT.symm ▸ trail⟩)

/-- The outer block goes back if there is one. -/
private theorem freesOuter (world : ExecuteSetting p H lib S base start C)
    (site : VerifySite (C.freeing value out stop) (executeEntry + 296) u)
    (null : cap = 0 ↔ out = 0) (small : cap ≤ 8000512)
    (state : FrameState H S base start executeShape C.sp C.rest mine k u.mem
      (C.opened out cap) (scriptBlocks out (24 * cap)))
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ExecuteDone p H S base start C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses state.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, regs, same, rest⟩ := freeOuter linked fixed.room hold
    (b := out + word (24 * cap)) (state.cells (48#64, 8, _) (by simp [ExecuteCall.opened]))
  refine .code path ?_
  by_cases none : out = 0
  · simp only [none, ↓reduceIte] at rest
    have zero : 24 * cap = 0 := by rw [null.mpr none]
    refine leaves (out := out) (cap := cap) world ⟨rest, regs⟩ (same.symm ▸ ?_)
      (same.symm ▸ code) next
    rw [zero] at state
    exact state
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcT, link, r10, r11⟩ := rest
    have some : 24 * cap ≠ 0 := by
      have := mt null.mp none
      omega
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, X86.Counts.distance] at r11
    have errIn : (C.err, 4) ∈ C.rest := by simp [ExecuteCall.rest]
    rw [blocks_some some] at state
    rw [← same] at state code
    refine state.destroy fixed opened_clear ⟨pcT, rfl, link, (closedRegs regs).1, fun _ _ => rfl⟩
      (by decide) r10 r11 (by omega) fun v siteV keep stateV => ?_
    exact leaves world ⟨siteV.pc, returnRegs regs siteV closedOwn⟩ stateV
      ((state.caller (rs := [(out, 24 * cap)]) (os := callSlots) fixed keep (by simp) fixed.calls
        errIn).trans code) next

/-- After one element comes the next one or the outer block. -/
private theorem freesNext (world : ExecuteSetting p H lib S base start C)
    (site : VerifySite (C.freeing value (out + word (24 * i))
      (out + word (24 * (i + 1 + rows.length)))) (executeEntry + 288) u)
    (bound : i + 1 + rows.length ≤ 8000512)
    (h : RowsLeft H S base start executeShape C.sp C.rest mine k u.mem
      (C.opened out cap) (out + word (24 * i) + 24#64) rows others)
    (code : readLE u.mem C.err 4 = status)
    (last : ∀ v, rows = [] → VerifySite (C.freeing value out
      (out + word (24 * (i + 1 + rows.length)))) (executeEntry + 296) v → v.mem = u.mem →
      Served p lib post v)
    (more : ∀ v, rows ≠ [] → VerifySite (C.freeing value (out + word (24 * (i + 1)))
        (out + word (24 * (i + 1 + rows.length)))) (executeEntry + 272) v →
      RowsLeft H S base start executeShape C.sp C.rest mine k v.mem (C.opened out cap)
        (out + word (24 * (i + 1))) rows others → readLE v.mem C.err 4 = status →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, same, rest⟩ := freeNext linked fixed.room hold
    (out := out) (h.state.cells (32#64, 8, _) (by simp [ExecuteCall.opened]))
  have test : (out + word (24 * (i + 1 + rows.length)) = out + word (24 * (i + 1))) ↔
      rows = [] := by
    rw [BitVec.add_right_inj, ← BitVec.toNat_inj, X86.Counts.value (by omega),
      X86.Counts.value (by omega), ← List.length_eq_zero_iff]
    omega
  rw [nextRow] at rest h
  simp only [test] at rest
  refine .code path ?_
  by_cases none : rows = []
  · simp only [none, ↓reduceIte] at rest
    exact last t none ⟨rest.1, by simpa [none] using rest.2⟩ same
  · simp only [none, ↓reduceIte] at rest
    exact more t none ⟨rest.1, rest.2⟩ (same.symm ▸ h) (same.symm ▸ code)

/-- The elements from the present one on go back. -/
private theorem freesRows (world : ExecuteSetting p H lib S base start C)
    (site : VerifySite (C.freeing value (out + word (24 * i)) (out + word (24 * (i + rows.length))))
      (executeEntry + 272) u) (even : out.toNat % 8 = 0)
    (some : rows ≠ []) (bound : i + rows.length ≤ 8000512)
    (h : RowsLeft H S base start executeShape C.sp C.rest mine k u.mem
      (C.opened out cap) (out + word (24 * i)) rows others)
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, VerifySite (C.freeing value out (out + word (24 * (i + rows.length))))
      (executeEntry + 296) v → FrameState H S base start executeShape C.sp C.rest mine k v.mem
        (C.opened out cap) others → readLE v.mem C.err 4 = status → Served p lib post v) :
    Served p lib post u := by
  induction rows generalizing i u with
  | nil => exact absurd rfl some
  | cons row rows hyp =>
    have fixed := world.fixed
    have linked := world.linked.work fixed.ses h.state.work
    have count : i + (row :: rows).length = i + 1 + rows.length := by
      rw [List.length_cons]
      omega
    rw [count] at site bound next
    have at_ := h.here 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, show word 0 = 0#64 from rfl,
      BitVec.add_zero] at at_
    obtain ⟨b, mem, part⟩ := h.inside some
    have read := fixed.ses.readable h.state.work (r := (out + word (24 * i), 24))
      ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ mem)),
        Part.trans (.head (by simp)) part⟩
    -- the state behind this element
    have rest (v : State) (site : VerifySite (C.freeing value (out + word (24 * i))
          (out + word (24 * (i + 1 + rows.length)))) (executeEntry + 288) v)
        (h : RowsLeft H S base start executeShape C.sp C.rest mine k v.mem
          (C.opened out cap) (out + word (24 * i) + 24#64) rows others)
        (code : readLE v.mem C.err 4 = status) : Served p lib post v := by
      refine freesNext world site bound h code (fun w none site same => ?_)
        fun w more site h code => hyp site more bound h code next
      refine next w site ?_ (same.symm ▸ code)
      have := h.state
      subst none
      exact same.symm ▸ this
    obtain ⟨pcU, r, m⟩ := u
    obtain ⟨pc, hold⟩ := site
    dsimp only at *
    subst pc
    obtain ⟨t, path, regs, same, after⟩ := freeRow linked hold read
      (rowEven even i (by omega)) at_.first at_.stop
    refine .code path ?_
    by_cases none : row.ptr = 0
    · simp only [none, ↓reduceIte] at after
      have empty : row.blocks = [] := by
        rw [StackRow.blocks, at_.null.mpr none]
        rfl
      refine rest t ⟨after, regs⟩ ?_ (same.symm ▸ code)
      rw [same]
      refine h.pop (rs := []) (os := []) fixed .refl (by simp) (by simp [FrameShape.Fits]) ?_
      have := h.state
      rwa [show rowBlocks (row :: rows) = row.blocks ++ rowBlocks rows from rfl, empty] at this
    · simp only [none, ↓reduceIte] at after
      obtain ⟨pcT, link, r10, r11⟩ := after
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, X86.Counts.distance] at r11
      refine h.free fixed opened_clear (mt at_.null.mp none) at_.small
        ⟨pcT, same, link, (freeingRegs regs).1, fun _ _ => rfl⟩ (by decide) r10 r11
        fun v siteV same left => ?_
      exact rest v ⟨siteV.pc, returnRegs regs siteV freeingOwn⟩ left
        ((same (C.err, 4) (by simp [ExecuteCall.rest])).trans code)

/-- All elements and the outer block go back, and the function returns. -/
theorem executeRelease (world : ExecuteSetting p H lib S base start C)
    (site : VerifySite (C.freeing value out (out + word (24 * rows.length)))
      (executeEntry + (if rows = [] then 296 else 272)) u)
    (h : ExecuteStage H S base start C mine k u.mem C.cells out cap rows)
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ExecuteDone p H S base start C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fits := h.stack.fits
  have small := h.stack.small
  have cells : Cells u.mem C.sp (C.opened out cap) :=
    List.forall_mem_cons.mpr ⟨h.stack.first, List.forall_mem_cons.mpr ⟨by
      have := h.stack.stop
      rwa [BitVec.add_assoc] at this, h.state.cells⟩⟩
  have state : FrameState H S base start executeShape C.sp C.rest mine k u.mem
      (C.opened out cap) (rowBlocks rows ++ scriptBlocks out (24 * cap)) :=
    { h.state.perm List.perm_append_comm with cells := cells }
  by_cases none : rows = []
  · subst none
    exact freesOuter world (by simpa using site) h.stack.null small state code next
  · simp only [none, ↓reduceIte] at site
    have zero : out + word (24 * 0) = out := BitVec.add_zero _
    have left : RowsLeft H S base start executeShape C.sp C.rest mine k u.mem
        (C.opened out cap) (out + word (24 * 0)) rows (scriptBlocks out (24 * cap)) := by
      rw [zero]
      have pos := List.length_pos_iff.mpr none
      exact ⟨state, h.stack.rows, fun _ => ⟨(out, 24 * cap), by
        rw [blocks_some (by omega)]
        exact List.mem_singleton_self _, .head (by omega)⟩, by omega⟩
    exact freesRows world (i := 0) (by rw [zero, Nat.zero_add]; exact site) h.even none
      (by omega) left code fun v site state code =>
        freesOuter world site h.stack.null small state code next

end BtcLean.Impl.ISA.RV64.CoreWitness
