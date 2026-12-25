import BtcLean.Impl.ISA.X86.FrameRelease
import BtcLean.Impl.ISA.X86.WitnessScriptInterpret
import BtcLean.Impl.ISA.X86.WitnessScriptLeaveCode

/-!
  # ExecuteWitnessScript releases its stack and returns on x86-64

  Whatever the result is, the function releases the elements of its script
  stack, their outer block and its frame.

  Checked claims:
  * All blocks of the function go back.
  * The caller reads the status that was stored before the release.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (lowByte_eq lowByte_move)
open StackBlock (spots)

/-- The registers during the release. -/
structure FreeSite (C : ExecuteCall) (fs out stop value pc : Word) (v : State) : Prop where
  /-- The program counter. -/
  pc : v.pc = pc
  /-- The thread base. -/
  tls : v.fsBase = fs
  /-- The direction flag is clear. -/
  direction : v.directionFlag = false
  /-- The stack pointer. -/
  top : v.regs 4 = C.sp
  /-- The frame pointer. -/
  frame : v.regs 5 = C.sp + 144#64
  /-- The end of the elements. -/
  stop : v.regs 12 = stop
  /-- The start of the elements. -/
  first : v.regs 14 = out
  /-- The result is one byte. -/
  value : (v.regs 15).truncate 8 = value.truncate 8

/-- The state of the caller after ExecuteWitnessScript. -/
structure ExecuteDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (C : ExecuteCall) (mine : List (Word × Nat)) (k : Nat)
    (value status : Word) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (C.sp + 160#64) fs C.g C.back v
  /-- The return value, which is one byte. -/
  value : (v.regs 0).truncate 8 = value.truncate 8
  /-- The status word. -/
  status : readLE v.mem C.err 4 = status
  /-- The storage. -/
  work : HeapWork H S base v.mem mine k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H (executeShape.range C.sp :: C.rest) start v.mem news

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs out stop value status : Word} {C : ExecuteCall}
  {mine others : List (Word × Nat)} {k cap i : Nat} {rows : List StackRow}
  {u : State} {post : State → Prop}

/-- The variables during the release: the end of the outer block is still
needed. -/
def ExecuteCall.freeing (C : ExecuteCall) (stop : Word) : List (Word × Nat × Word) :=
  (80#64, 8, stop) :: C.cells

/-- They are above the stack of the storage calls. -/
theorem freeing_clear {a : Word} : Clearance executeShape (C.freeing a) := by
  simp only [Clearance, ExecuteCall.freeing, ExecuteCall.cells, cellSlots, List.map_cons,
    List.map_nil]
  decide

/-- The epilogue in terms of the caller's state. -/
private theorem leaves (world : ExecuteSetting p H lib S base start fs C)
    (site : FreeSite C fs out stop value (executeEntry + 481) u)
    (state : FrameState H S base start executeShape C.sp C.rest mine k u.mem (C.freeing a) [])
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses state.work
  have canary := (fixed.ses.canary state.work).trans world.guard
  have at_ (o : Word) (w : Word) (mem : (o, 8, w) ∈ C.cells) : readLE u.mem (C.sp + o) 8 = w :=
    state.cells _ (List.mem_cons_of_mem _ mem)
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame, r12, r14, r15⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, topT, keptT, tlsT, memT, valueT⟩ := executeLeave (g := C.g) (f := f)
    linked fixed.room frame fixed.ses.tls canary (at_ 88#64 _ (by simp [ExecuteCall.cells]))
    (at_ 104#64 _ (by simp [ExecuteCall.cells])) (at_ 112#64 _ (by simp [ExecuteCall.cells]))
    (at_ 120#64 _ (by simp [ExecuteCall.cells])) (at_ 128#64 _ (by simp [ExecuteCall.cells]))
    (at_ 136#64 _ (by simp [ExecuteCall.cells])) (at_ 144#64 _ (by simp [ExecuteCall.cells]))
    (at_ 152#64 _ (by simp [ExecuteCall.cells])) world.user
  obtain ⟨news, trail, -⟩ := state.trail
  exact .code path (next t ⟨⟨pcT, topT, keptT, tlsT, path.direction.trans df⟩,
    by rw [valueT, lowByte_move, r15], memT.symm ▸ code, memT.symm ▸ state.work,
    news, memT.symm ▸ trail⟩)

/-- The outer block goes back if there is one. -/
private theorem freesOuter (world : ExecuteSetting p H lib S base start fs C)
    (site : FreeSite C fs out stop value (executeEntry + 461) u)
    (null : cap = 0 ↔ out = 0)
    (small : cap ≤ 2048)
    (state : FrameState H S base start executeShape C.sp C.rest mine k u.mem
      (C.freeing (out + word (24 * cap))) (scriptBlocks out (24 * cap)))
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses state.work
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame, r12, r14, r15⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, rest⟩ := freeOuter (f := f) (fs := fsV) linked fixed.room top frame r14
    (state.cells (80#64, 8, _) List.mem_cons_self)
  by_cases none : out = 0
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcT, tlsT, regs, same⟩ := rest
    have zero : 24 * cap = 0 := by rw [null.mpr none]
    refine .code path (leaves world ⟨pcT, tlsT, path.direction.trans df, (regs 4).trans top,
      (regs 5).trans frame, (regs 12).trans r12, (regs 14).trans r14, lowByte_eq (regs 15) r15⟩
      (a := out + word (24 * cap)) (same.symm ▸ ?_) (same.symm ▸ code) next)
    rw [zero] at state ⊢
    exact state
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨call, r7, r6⟩ := rest
    have some : 24 * cap ≠ 0 := by
      have := mt null.mp none
      omega
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, Counts.distance] at r6
    have s1 := state.call fixed freeing_clear call
    have linkKeep : H.Keeps ([] ++ spots C.sp [(18446744073709551608#64, 8)]) m t.mem :=
      state.own (rs := []) fixed (callChanges call) (by simp) fixed.link
    have errIn : (C.err, 4) ∈ C.rest := by simp [ExecuteCall.rest]
    have code1 := (state.caller (rs := []) fixed linkKeep (by simp) fixed.link errIn).trans code
    rw [blocks_some some] at s1
    refine .code path (s1.destroy fixed freeing_clear call (path.direction.trans df) (by decide)
      r7 r6 (by omega) fun v siteV keep stateV => ?_)
    have kept := calleeSaved_all.mp siteV.kept
    exact leaves world ⟨siteV.pc, siteV.tls, siteV.direction, siteV.top, kept.2.1.trans frame,
      kept.2.2.1.trans r12, kept.2.2.2.2.1.trans r14, lowByte_eq kept.2.2.2.2.2 r15⟩ stateV
      ((s1.caller (rs := [(out, 24 * cap)]) (os := callSlots) fixed keep (by simp) fixed.calls
        errIn).trans code1) next

/-- After one element comes the next one or the outer block. -/
private theorem freesNext (world : ExecuteSetting p H lib S base start fs C)
    (site : FreeSite C fs out (out + word (24 * (i + 1 + rows.length))) value (executeEntry + 452)
      u) (cur : u.regs 3 = out + word (24 * i)) (bound : i + 1 + rows.length ≤ 2048)
    (h : RowsLeft H S base start executeShape C.sp C.rest mine k u.mem
      (C.freeing stop) (out + word (24 * i) + 24#64) rows others)
    (code : readLE u.mem C.err 4 = status)
    (last : ∀ v, rows = [] → FreeSite C fs out (out + word (24 * (i + 1 + rows.length))) value
      (executeEntry + 461) v → v.mem = u.mem → Served p lib post v)
    (more : ∀ v, rows ≠ [] → FreeSite C fs out (out + word (24 * (i + 1 + rows.length))) value
      (executeEntry + 432) v → v.regs 3 = out + word (24 * (i + 1)) →
      RowsLeft H S base start executeShape C.sp C.rest mine k v.mem (C.freeing stop)
        (out + word (24 * (i + 1))) rows others → readLE v.mem C.err 4 = status →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  have step : out + word (24 * i) + 24#64 = out + word (24 * (i + 1)) := by
    rw [BitVec.add_assoc, show (24#64 : Word) = word 24 from rfl, Counts.add, Nat.mul_add_one]
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame, r12, r14, r15⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, r3, regs, same⟩ := freeNext (f := f) (fs := fsV) linked cur r12
  have site (pc : Word) (at_ : t.pc = pc) : FreeSite C fsV out
      (out + word (24 * (i + 1 + rows.length))) value pc t :=
    ⟨at_, tlsT, path.direction.trans df, (regs 4 (by decide)).trans top,
      (regs 5 (by decide)).trans frame, (regs 12 (by decide)).trans r12,
      (regs 14 (by decide)).trans r14, lowByte_eq (regs 15 (by decide)) r15⟩
  have test : (out + word (24 * (i + 1 + rows.length)) = out + word (24 * i) + 24#64) ↔
      rows = [] := by
    rw [step, BitVec.add_right_inj, ← BitVec.toNat_inj, Counts.value (by omega),
      Counts.value (by omega), ← List.length_eq_zero_iff]
    omega
  simp only [test] at pcT
  refine .code path ?_
  by_cases none : rows = []
  · exact last t none (site _ (by rw [pcT, ite_eq_left none])) same
  · refine more t none (site _ (by rw [pcT, ite_eq_right none])) (r3.trans step) ?_
      (same.symm ▸ code)
    rw [same, ← step]
    exact h

/-- The elements from the present one on go back. -/
private theorem freesRows (world : ExecuteSetting p H lib S base start fs C)
    (site : FreeSite C fs out (out + word (24 * (i + rows.length))) value (executeEntry + 432) u)
    (cur : u.regs 3 = out + word (24 * i)) (some : rows ≠ []) (bound : i + rows.length ≤ 2048)
    (h : RowsLeft H S base start executeShape C.sp C.rest mine k u.mem
      (C.freeing stop) (out + word (24 * i)) rows others)
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, FreeSite C fs out (out + word (24 * (i + rows.length))) value
      (executeEntry + 461) v → FrameState H S base start executeShape C.sp C.rest mine k v.mem
        (C.freeing stop) others → readLE v.mem C.err 4 = status → Served p lib post v) :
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
        Part.trans (.head (by simp)) part⟩ (by simp)
    -- the state behind this element
    have rest (v : State) (site : FreeSite C fs out (out + word (24 * (i + 1 + rows.length))) value
        (executeEntry + 452) v) (cur : v.regs 3 = out + word (24 * i))
        (h : RowsLeft H S base start executeShape C.sp C.rest mine k v.mem
          (C.freeing stop) (out + word (24 * i) + 24#64) rows others)
        (code : readLE v.mem C.err 4 = status) : Served p lib post v := by
      refine freesNext world site cur bound h code (fun w none site same => ?_)
        fun w more site cur h code => hyp site cur more bound h code next
      refine next w site ?_ (same.symm ▸ code)
      have := h.state
      subst none
      exact same.symm ▸ this
    obtain ⟨pcU, r, f, m, fsV⟩ := u
    obtain ⟨pc, tls, df, top, frame, r12, r14, r15⟩ := site
    dsimp only at *
    subst pc tls
    obtain ⟨-, t, path, after⟩ := freeRow (f := f) (fs := fsV) linked fixed.room top cur read
      at_.first at_.stop
    refine .code path ?_
    by_cases none : row.ptr = 0
    · simp only [none, ↓reduceIte] at after
      obtain ⟨pcT, tlsT, regs, same⟩ := after
      have empty : row.blocks = [] := by
        rw [StackRow.blocks, at_.null.mpr none]
        rfl
      refine rest t ⟨pcT, tlsT, path.direction.trans df, (regs 4 (by decide)).trans top,
        (regs 5 (by decide)).trans frame, (regs 12 (by decide)).trans r12,
        (regs 14 (by decide)).trans r14, lowByte_eq (regs 15 (by decide)) r15⟩
        ((regs 3 (by decide)).trans cur) ?_ (same.symm ▸ code)
      rw [same]
      refine h.pop (rs := []) (os := []) fixed .refl (by simp) (by simp [FrameShape.Fits]) ?_
      have := h.state
      rwa [show rowBlocks (row :: rows) = row.blocks ++ rowBlocks rows from rfl, empty] at this
    · simp only [none, ↓reduceIte] at after
      obtain ⟨call, r7, r6⟩ := after
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, Counts.distance] at r6
      refine h.free fixed freeing_clear (mt at_.null.mp none) at_.small call
        (path.direction.trans df) (by decide) r7 r6 fun v siteV same left => ?_
      have kept := calleeSaved_all.mp siteV.kept
      exact rest v ⟨siteV.pc, siteV.tls, siteV.direction, siteV.top, kept.2.1.trans frame,
        kept.2.2.1.trans r12, kept.2.2.2.2.1.trans r14, lowByte_eq kept.2.2.2.2.2 r15⟩
        (kept.1.trans cur) left ((same (C.err, 4) (by simp [ExecuteCall.rest])).trans code)

/-- All elements and the outer block go back, and the function returns. -/
theorem executeRelease (world : ExecuteSetting p H lib S base start fs C)
    (site : FreeSite C fs out (out + word (24 * rows.length)) value
      (executeEntry + (if rows = [] then 461 else 421)) u)
    (h : ExecuteStage H S base start C mine k u.mem C.cells out cap rows)
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fits := h.stack.fits
  have small := h.stack.small
  have cells : Cells u.mem C.sp (C.freeing (out + word (24 * cap))) :=
    List.forall_mem_cons.mpr ⟨by
      have := h.stack.stop
      rwa [BitVec.add_assoc] at this, h.state.cells⟩
  have state : FrameState H S base start executeShape C.sp C.rest mine k u.mem
      (C.freeing (out + word (24 * cap))) (rowBlocks rows ++ scriptBlocks out (24 * cap)) :=
    { h.state.perm List.perm_append_comm with cells := cells }
  by_cases none : rows = []
  · subst none
    exact freesOuter world (by simpa using site) h.stack.null small state code next
  · simp only [none, ↓reduceIte] at site
    have linked := world.linked.work world.fixed.ses h.state.work
    have left : RowsLeft H S base start executeShape C.sp C.rest mine k u.mem
        (C.freeing (out + word (24 * cap))) (out + word (24 * 0)) rows
          (scriptBlocks out (24 * cap)) := by
      have zero : out + word (24 * 0) = out := BitVec.add_zero _
      rw [zero]
      have pos := List.length_pos_iff.mpr none
      exact ⟨state, h.stack.rows, fun _ => ⟨(out, 24 * cap), by
        rw [blocks_some (by omega)]
        exact List.mem_singleton_self _, .head (by omega)⟩, by omega⟩
    obtain ⟨pcU, r, f, m, fsV⟩ := u
    obtain ⟨pc, tls, df, top, frame, r12, r14, r15⟩ := site
    dsimp only at *
    subst pc tls
    obtain ⟨-, t, path, pcT, tlsT, r3, regs, same⟩ := freeStart (r := r) (f := f) (fs := fsV) linked
    refine .code path (freesRows world (i := 0) ⟨pcT, tlsT, path.direction.trans df,
      (regs 4 (by decide)).trans top, (regs 5 (by decide)).trans frame,
      ((regs 12 (by decide)).trans r12).trans (by rw [Nat.zero_add]),
      (regs 14 (by decide)).trans r14, lowByte_eq (regs 15 (by decide)) r15⟩
      ((r3.trans r14).trans (BitVec.add_zero _).symm) none (by omega) (same.symm ▸ left)
      (same.symm ▸ code) fun v site state code =>
        freesOuter world site h.stack.null small state code next)

end BtcLean.Impl.ISA.X86.Witness
