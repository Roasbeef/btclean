import BtcLean.Impl.ISA.X86.CoreTapscriptFrom
import BtcLean.Impl.ISA.X86.CoreTapscriptLinked
import BtcLean.Impl.ISA.X86.CoreTapscriptRule
import BtcLean.Impl.ISA.X86.CoreTapscriptScan

/-!
  # From the OP_SUCCESS scan to the return of x86-64 ExecuteWitnessScript

  The scan starts at offset 574 with the copied stack in place. A found
  OP_SUCCESS and a truncated push go straight to the release of the stack.
  A script that parses goes on to the limit of 1000 items, to the length
  test of the items and to EvalScript.

  Checked claims:
  * The frame of ExecuteWitnessScript gives the ranges and facts of the scan.
  * Every end of the scan returns the verdict of the tapscript rule.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Impl.ISA.X86.Witness
open BtcLean.Script (ScriptError OpSuccessScan)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out value status : Word} {C : ExecuteCall}
  {mine : List (Word × Nat)} {k cap cost : Nat} {rows : List StackRow}
  {items : List (List UInt8)} {result : Except ScriptError (List (List UInt8))} {u : State}
  {post : State → Prop}

/-- A run from a state at a known address. -/
theorem arriveAt {s : State} {a : Word} {q : State → Prop} (pc : s.pc = a)
    (h : CheckedArrives p ⟨a, s.regs, s.flags, s.mem, s.fsBase⟩ q) :
    ∃ t, CheckedTrace p s t ∧ q t := by
  obtain ⟨pcS, r, f, m, fsS⟩ := s
  dsimp only at pc
  subst pc
  obtain ⟨-, t, path, q⟩ := h
  exact ⟨t, path, q⟩

/-- The ranges of the scan in the frame of ExecuteWitnessScript. -/
theorem scanRoom (world : ExecuteSetting p H lib S base start fs C)
    (h : ExecuteStage H S base start C mine k m C.cells out cap rows) :
    ScanRoom p fs C.sp C.script C.data C.err C.code.length := by
  have fixed := world.fixed
  have errIn : (C.err, 4) ∈ C.rest := by simp [ExecuteCall.rest]
  exact ⟨fixed.room, fixed.ses.tls, fixed.ses.away.mono fixed.frame.inside,
    world.input.objectClear _ List.mem_cons_self, world.input.clear _ List.mem_cons_self,
    fixed.apart _ errIn, world.errSome,
    fixed.ses.writable h.state.work (r := (C.err, 4)) ⟨S, List.mem_cons_self, fixed.inside _ errIn⟩
      (by simp)⟩

/-- The facts of the scan in the frame of ExecuteWitnessScript. -/
theorem scanEnv (world : ExecuteSetting p H lib S base start fs C) (tap : TapLinked p base)
    (h : ExecuteStage H S base start C mine k m C.cells out cap rows) :
    ScanEnv p fs C.guard C.sp C.script C.data C.err C.flags out
      (out + word (24 * rows.length)) C.code m := by
  have fixed := world.fixed
  have links := tap.work fixed.ses h.state.work
  obtain ⟨news, trail, -⟩ := h.state.trail
  have last := h.stack.last
  rw [BitVec.add_assoc, show (64#64 : Word) + 8#64 = 72#64 by decide] at last
  refine ⟨world.linked.work fixed.ses h.state.work, links.reader, links.test,
    (fixed.ses.canary h.state.work).trans world.guard, world.input.now trail, ?_⟩
  simp only [scanCells, Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  exact ⟨h.state.cells (24#64, 8, C.err) (by simp [ExecuteCall.cells]),
    h.state.cells (32#64, 4, C.flags) (by simp [ExecuteCall.cells]), h.stack.first, last⟩

/-- The end of the items is the start exactly for an empty stack. -/
private theorem endTest (fits : rows.length ≤ cap) (small : cap ≤ 8000512) :
    (out + word (24 * rows.length) = out) ↔ rows = [] := by
  rw [← List.length_eq_zero_iff]
  constructor
  · intro eq
    by_contra some
    exact absurd (beq_iff_eq.mpr eq) (by
      rw [Counts.differ out (by omega) (by omega)]
      decide)
  · intro none
    rw [none]
    exact BitVec.add_zero _

/-- From offset 416 the stack is released and the function returns. -/
theorem releaseFrom (world : ExecuteSetting p H lib S base start fs C)
    (h : ExecuteStage H S base start C mine k u.mem C.cells out cap rows)
    (pc : u.pc = executeEntry + 416) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp) (frame : u.regs 5 = C.sp + 144#64)
    (last : u.regs 12 = out + word (24 * rows.length)) (first : u.regs 14 = out)
    (low : (u.regs 15).truncate 8 = value.truncate 8) (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  obtain ⟨t, path, pcT, tlsT, regs, same⟩ := arriveAt pc (stopStart (f := u.flags)
    (fs := u.fsBase) linked last first)
  simp only [endTest h.stack.fits h.stack.small] at pcT
  exact .code path (executeRelease world ⟨pcT, tlsT.trans tls, path.direction.trans df,
    (regs 4).trans top, (regs 5).trans frame, (regs 12).trans last, (regs 14).trans first,
    by rw [regs 15]; exact low⟩ (same.symm ▸ h) (same.symm ▸ code) next)

/-- Long items fail before EvalScript, and short ones go to it. -/
theorem fromLengths (world : ExecuteSetting p H lib S base start fs C.narrow)
    (runs : EvalNarrow p H lib S base start fs C items cost result)
    (h : ExecuteStage H S base start C.narrow mine (k + cost) u.mem C.cells out cap rows)
    (same : stackItems rows = items) (few' : rows.length ≤ 1000) (some : rows ≠ [])
    (cell : readLE u.mem (C.sp + 40#64) 8 = out + word (24 * rows.length))
    (pc : u.pc = executeEntry + 374) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp) (frame : u.regs 5 = C.sp + 144#64) (cur : u.regs 13 = out)
    (script : u.regs 14 = C.script)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  have few : rows.length ≤ 8000512 := h.stack.fits.trans h.stack.small
  have pos := List.length_pos_iff.mpr some
  obtain ⟨w, path, pcW, tlsW, regs, same'⟩ := arriveAt pc (lengths (r := u.regs) (f := u.flags)
    (fs := u.fsBase) (left := rows.length - 1) (i := 0) linked fixed.room frame
    (cur.trans (BitVec.add_zero _).symm) few cell (fun i lt => h.now fixed lt) (by omega))
  have dfW := path.direction.trans df
  have topW := (regs 4 (by decide) (by decide)).trans top
  have frameW := (regs 5 (by decide) (by decide)).trans frame
  refine .code path ?_
  by_cases short : ∀ row ∈ rows, row.bytes.length ≤ 520
  · have rule : itemsRule items result = leftRule result := by
      refine ite_eq_right fun long => ?_
      obtain ⟨item, mem, gt⟩ := List.any_eq_true.mp long
      rw [← same, stackItems, List.mem_reverse, List.mem_map] at mem
      obtain ⟨row, mem, rfl⟩ := mem
      exact absurd (short row mem) (by simpa using gt)
    rw [rule] at next
    exact runs (same'.symm ▸ h) same few' short
      (pcW.trans (by rw [List.drop_zero, ite_eq_left short]))
      (tlsW.trans tls) dfW topW frameW ((regs 14 (by decide) (by decide)).trans script) next
  · rw [List.drop_zero, ite_eq_right short] at pcW
    have long : itemsRule items result = .error (.script .pushSize) := by
      refine ite_eq_left (List.any_eq_true.mpr ?_)
      push Not at short
      obtain ⟨row, mem, gt⟩ := short
      refine ⟨row.bytes, ?_, by simpa using gt⟩
      rw [← same, stackItems, List.mem_reverse]
      exact List.mem_map_of_mem mem
    rw [long] at next
    have h2 : ExecuteStage H S base start C.narrow mine (k + cost) w.mem C.cells out cap rows :=
      same'.symm ▸ h
    have own := fixed.ses.writable h2.state.work (r := (C.err, 4))
      ⟨S, List.mem_cons_self, fixed.inside _ (by simp [ExecuteCall.rest])⟩ (by simp)
    have last := h2.stack.last
    rw [BitVec.add_assoc, show (64#64 : Word) + 8#64 = 72#64 by decide] at last
    obtain ⟨x, path, pcX, tlsX, r12, r14, regsX, sameX⟩ := arriveAt pcW (checkFailed
      (r := w.regs) (f := w.flags) (fs := w.fsBase) (world.linked.work fixed.ses h2.state.work)
      fixed.room frameW (h2.state.cells (24#64, 8, C.err) (by simp [ExecuteCall.cells]))
      world.errSome own h2.stack.first last)
    exact .code path (executeFail world (h2.stored fixed sameX) pcX (tlsX.trans (tlsW.trans tls))
      (path.direction.trans dfW) ((regsX 4 (by decide) (by decide) (by decide)).trans topW)
      ((regsX 5 (by decide) (by decide) (by decide)).trans frameW) r12 r14
      (sameX ▸ status_read (by decide)) fun v done => next v (ExecuteDone.widen (C := C)
        { done with work := done.work.fewer }))

/-- The slots of the scan are apart from these frame slots. -/
private theorem slotRead {m heap : Memory} {sp : Word} {o : Word} {n : Nat}
    (keep : Changes (spots sp scanSlots) m heap)
    (far : ∀ z ∈ scanSlots, SlotsApart z (o, n)) : readLE heap (sp + o) n = readLE m (sp + o) n :=
  keep.read (Clear.apart (r := (sp + o, n)) fun r mem =>
    spots_apart (sp := sp) (os := scanSlots) (zs := [(o, n)]) (by simpa using far) r mem _
      List.mem_cons_self)

/-- From the start of the scan at offset 574 to the return. -/
theorem scanExits (world : ExecuteSetting p H lib S base start fs C.narrow)
    (tap : TapLinked p base) (policy : C.flags &&& 524288#64 = 0)
    (runs : EvalNarrow p H lib S base start fs C items cost result)
    (h : ExecuteStage H S base start C.narrow mine (k + cost) u.mem C.cells out cap rows)
    (same : stackItems rows = items)
    (first : readLE u.mem (C.sp + 16#64) 8 = out)
    (last : readLE u.mem (C.sp + 40#64) 8 = out + word (24 * rows.length))
    (pc : u.pc = executeEntry + 574) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp) (frame : u.regs 5 = C.sp + 144#64) (script : u.regs 14 = C.script)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k
      (spendValue (tapRule C.code items result)) (spendStatus (tapRule C.code items result)) v →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have few : rows.length ≤ 8000512 := h.stack.fits.trans h.stack.small
  have room := scanRoom world h
  obtain ⟨v, path, tlsV, dfV, topV, frameV, -, heap, keep, stop⟩ := scanRun (q := u.regs 13)
    room (scanEnv world tap h) pc tls top frame rfl script df
  refine .code path ?_
  have h1 : ExecuteStage H S base start C.narrow mine (k + cost) heap C.cells out cap rows :=
    h.changes (rs := []) (os := scanSlots) fixed (by simpa using keep) (by simp) (by decide)
      (by decide) (h.state.cells.changes keep (spots_apart (by
        simp only [scanSlots, ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
        decide)))
  have stackLast := h1.stack.last
  rw [BitVec.add_assoc, show (64#64 : Word) + 8#64 = 72#64 by decide] at stackLast
  have errAt := h1.state.cells (24#64, 8, C.err) (by simp [ExecuteCall.cells])
  unfold tapRule at next
  simp only [ExecuteCall.narrow_code, ExecuteCall.narrow_flags, ExecuteCall.narrow_err,
    ExecuteCall.narrow_sp, ExecuteCall.narrow_script] at stop
  generalize OpSuccessScan.scan C.code = s at stop next
  cases s with
  | found =>
    obtain ⟨r12, r14, rest⟩ := stop
    rw [ite_eq_left policy] at rest
    obtain ⟨pcV, r15, memV⟩ := rest
    exact releaseFrom world (h1.stored fixed memV) pcV tlsV dfV topV frameV r12 r14
      (r15.trans (show (1 : BitVec 8) = (1#64 : Word).truncate 8 by decide))
      (memV ▸ status_read (by decide)) fun v done => next v
        (ExecuteDone.widen (C := C) { done with work := done.work.fewer })
  | malformed =>
    obtain ⟨pcV, r15, r12, r14, memV⟩ := stop
    exact releaseFrom world (h1.stored fixed memV) pcV tlsV dfV topV frameV r12 r14
      (by rw [r15]; rfl) (memV ▸ (status_read (by decide)).trans badOpcode_status.symm)
      fun v done => next v
        (ExecuteDone.widen (C := C) { done with work := done.work.fewer })
  | exhausted =>
    obtain ⟨pcV, r12, r14, memV⟩ := stop
    subst memV
    have linkedV := world.linked.work fixed.ses h1.state.work
    have first' : readLE v.mem (C.sp + 16#64) 8 = out := (slotRead keep (by decide)).trans first
    have last' : readLE v.mem (C.sp + 40#64) 8 = out + word (24 * rows.length) :=
      (slotRead keep (by decide)).trans last
    obtain ⟨w, path2, tlsW, rest⟩ := arriveAt pcV (scanSize (r := v.regs) (f := v.flags)
      (fs := v.fsBase) linkedV room.room frameV first' last' few errAt world.errSome room.own)
    refine .code path2 ?_
    have dfW := path2.direction.trans dfV
    have count : items.length = rows.length := by rw [← same, stackItems_length]
    by_cases big : rows.length ≤ 1000
    · rw [ite_eq_left big] at rest
      obtain ⟨pcW, r13W, keptW, memW⟩ := rest
      rw [ite_eq_right (show ¬1000 < items.length by omega)] at next
      have h2 : ExecuteStage H S base start C.narrow mine (k + cost) w.mem C.cells out cap
          rows :=
        memW ▸ h1
      have topW := (keptW 4 (by decide)).trans topV
      have frameW := (keptW 5 (by decide)).trans frameV
      have scriptW := (keptW 14 (by decide)).trans r14
      by_cases none : rows = []
      · subst none
        simp only [List.length_nil, ↓reduceIte] at pcW
        have rule : itemsRule items result = leftRule result := by
          rw [← same]
          rfl
        rw [rule] at next
        exact runs h2 same (by simp) (by simp) pcW (tlsW.trans tlsV) dfW topW frameW scriptW next
      · have pos : rows.length ≠ 0 := by simpa using none
        rw [ite_eq_right pos] at pcW
        exact fromLengths world runs h2 same big none (memW ▸ last') pcW (tlsW.trans tlsV) dfW topW
          frameW (r13W pos) scriptW next
    · rw [ite_eq_right big] at rest
      obtain ⟨pcW, r12W, r14W, keptW, memW⟩ := rest
      rw [ite_eq_left (show 1000 < items.length by omega)] at next
      exact executeFail world (h1.stored fixed memW) pcW (tlsW.trans tlsV) dfW
        ((keptW 4 (by decide)).trans topV) ((keptW 5 (by decide)).trans frameV)
        (r12W.trans stackLast) (r14W.trans h1.stack.first)
        (memW ▸ (status_read (by decide)).trans stackSize_status.symm) fun v done => next v
          (ExecuteDone.widen (C := C) { done with work := done.work.fewer })

end BtcLean.Impl.ISA.X86.CoreTapscript
