import BtcLean.Impl.ISA.X86.InterpreterEnter
import BtcLean.Impl.ISA.X86.InterpreterExit

/-!
  # EvalScript on an empty script

  A native SegWit input has an empty unlocking script. The prologue then
  skips the loop and its counters. It stores the status for success and goes
  to the common exit.

  Checked claims:
  * The call succeeds and leaves the script stack as it is.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Script (ScriptError)
open StackBlock (spots)

set_option maxRecDepth 65536

section Code

variable {p : Permissions} {m : Memory} {fs sp err exec flags data : Word} {r : Nat → Word}
  {f : Flags} {heap : Memory} {a : Word × Nat} {os : List (Word × Nat)} {k n : Nat} {v : Word}

/-- One more store to a listed slot. -/
private theorem slotStore (h : Changes (a :: (exec, n) :: spots sp os) m heap) (o : Word)
    (fit : ∃ r ∈ os, (o - r.1).toNat + k ≤ r.2) :
    Changes (a :: (exec, n) :: spots sp os) m (storeLE k heap (sp + o) v) := by
  obtain ⟨r, mem, fits⟩ := fit
  exact h.trans (.behind (.behind (StackBlock.spotStore mem fits heap v)))

/-- One more store to the execution data. -/
private theorem execStore (h : Changes (a :: (exec, n) :: spots sp os) m heap) {o : Word}
    (fit : o.toNat + k ≤ n) :
    Changes (a :: (exec, n) :: spots sp os) m (storeLE k heap (exec + o) v) :=
  h.trans (.store (List.mem_cons_of_mem _ List.mem_cons_self) fit (by simp) heap v)

/-- A block outside the stack is apart from each slot. -/
private theorem slotAway {b : Word} {w n : Nat}
    (away : DisjointRead b w (sp - BitVec.ofNat 64 65760) (65760 + 1856)) (o : Word)
    (fit : (o + BitVec.ofNat 64 65760).toNat + n ≤ 65760 + 1856) :
    DisjointRead b w (sp + o) n := by
  have gap := away.field (o + BitVec.ofNat 64 65760).toNat n fit
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq,
    show sp - BitVec.ofNat 64 65760 + (o + BitVec.ofNat 64 65760) = sp + o by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm o, ← BitVec.add_assoc (-_),
        BitVec.add_left_neg, BitVec.zero_add]] at gap

/-- An empty script leads from the size check to the common exit. -/
theorem enterEmpty (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (errAt : readLE m (sp + 152#64) 8 = err)
    (execAt : readLE m (sp + 80#64) 8 = exec) (flagsAt : readLE m (sp + 104#64) 4 = flags)
    (first : readLE m (sp + 88#64) 8 = data) (last : readLE m (sp + 144#64) 8 = data)
    (one : readLE m (sp + 66#64) 1 = 1) (alt : readLE m (sp + 320#64) 8 = 0)
    (altEnd : readLE m (sp + 328#64) 8 = 0)
    (errWrite : UserSpan p.writable err 4) (execWrite : UserSpan p.writable exec 40)
    (errAway : DisjointRead err 4 (sp - BitVec.ofNat 64 65760) (65760 + 1856))
    (execAway : DisjointRead exec 40 (sp - BitVec.ofNat 64 65760) (65760 + 1856)) :
    CheckedArrives p ⟨evalEntry + 335, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 1344 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = 0 ∧ t.regs 15 = 0 ∧ t.regs 14 = 1 ∧
      Changes ((err, 4) :: (exec, 40) :: spots sp [(67#64, 5)]) m t.mem ∧
      readLE t.mem err 4 = 0) := by
  have whole := linked
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  have w36 := execWrite.field 36 4 (by decide)
  have w33 := execWrite.field 33 1 (by decide)
  rw [show evalEntry + 335 = Piece.start.base + 335 by decide]
  x86_steps 1 linked ex room [frame, errAt, last]
  x86_steps 5 linked ex room [frame, execAt, flagsAt, first, last, StackReads.beyondTop errAway,
    StackReads.beyond execAway, lt_irrefl, decide_false, Bool.not_false, ↓reduceIte]
  rw [show Piece.start.base + 8094#64 = evalEntry + 8094 by decide]
  generalize next : storeLE 1 _ _ _ = heap
  have keep : Changes ((err, 4) :: (exec, 40) :: spots sp [(67#64, 5)]) m heap := by
    rw [← next]
    refine execStore (execStore ?_ (by decide)) (by decide)
    refine slotStore (slotStore ?_ _ (by decide)) _ (by decide)
    exact Changes.wider (.store List.mem_cons_self (off := 0) (by decide) (by simp) _ _)
  have same (o : Word) (i : Nat) (fit : (o + 65760#64).toNat + i ≤ 67616)
      (far : SlotsApart (67#64, 5) (o, i)) : readLE heap (sp + o) i = readLE m (sp + o) i :=
    keep.read (List.forall_mem_cons.mpr ⟨slotAway errAway o fit,
      List.forall_mem_cons.mpr ⟨slotAway execAway o fit,
        List.forall_mem_singleton.mpr far.spots.reads⟩⟩)
  have now := whole.changes keep (List.forall_mem_cons.mpr ⟨errWrite, List.forall_mem_cons.mpr
    ⟨execWrite, List.forall_mem_singleton.mpr (room.store 67#64 5 (by decide))⟩⟩)
  have errNow := (same 152#64 8 (by decide) (by decide)).trans errAt
  have firstNow := (same 320#64 8 (by decide) (by decide)).trans alt
  have lastNow := (same 328#64 8 (by decide) (by decide)).trans altEnd
  have oneNow := (same 66#64 1 (by decide) (by decide)).trans one
  refine enterPiece .tail 78 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 2 code exT room [frame, errNow, firstNow, lastNow, oneNow,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
    rfl, keep.trans (.wider (.store List.mem_cons_self (off := 0) (by decide) (by simp) _ _)),
    StackReads.four ..⟩

end Code

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {fs exec out : Word} {E : EvalCall} {mine : List (Word × Nat)} {k cap : Nat}
  {rows : List StackRow} {u : State} {post : State → Prop}

/-- EvalScript accepts the empty script and keeps the stack. -/
theorem evalEmpty (fixed : EvalFixed p H lib S base u.mem fs E)
    (entry : EvalEntry p H S base fs E exec out cap rows mine k u) (empty : E.code = [])
    (statics : ∀ g ∈ staticGuards, readLE u.mem (evalEntry + g) 1 = 1 ∧
      UserSpan p.readable (evalEntry + g) 1 ∧
      ∀ r ∈ entryRanges E exec, Apart r (evalEntry + g, 1))
    (next : ∀ v, EvalDone p H S base u.mem fs E mine k (.ok (stackItems rows)) out cap rows v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨t, path, ⟨pc, top, frame, -, tls, df⟩, linked, total, cells⟩ := entry.opens fixed statics
  have hit (o : Word) (i : Nat) (v : Word) {heap : Memory}
      (cells : Cells heap E.sp (openCells E u.regs)) (mem : (o, i, v) ∈ openCells E u.regs) :
      readLE heap (E.sp + o) i = v := cells _ mem
  have none : E.data + word E.code.length = E.data := by simp [empty, word]
  have saved := entry.saved
  rw [calleeSaved_all] at saved
  obtain ⟨g3, g5, g12, g13, g14, g15⟩ := saved
  obtain ⟨pcT, r, f, m, fsT⟩ := t
  dsimp only at *
  subst pc tls
  obtain ⟨-, t1, path1, pc1, tls1, top1, frame1, -, r13, r15, r14, keep, status⟩ := enterEmpty
    linked room frame (hit 152#64 8 E.err cells (by simp [openCells, openedCells]))
    (hit 80#64 8 exec cells (by simp [openCells, openedCells, entry.execArg]))
    (hit 104#64 4 E.flags cells (by simp [openCells, openedCells, entry.flagsArg]))
    (hit 88#64 8 E.data cells (by simp [openCells, scriptCells]))
    ((hit 144#64 8 _ cells (by simp [openCells, scriptCells])).trans none)
    (hit 66#64 1 1 cells (by simp [openCells]))
    (hit 320#64 8 0 cells (by simp [openCells, scriptCells]))
    (hit 328#64 8 0 cells (by simp [openCells, scriptCells]))
    (span_part fixed.ses.write fixed.errInside (by decide : 4 < 2 ^ 47))
    (span_part fixed.ses.write entry.execInside (by decide : 40 < 2 ^ 47))
    fixed.errApart.symm.reads entry.execApart.symm.reads (f := f) (fs := fsT)
  replace cells := cells.changes keep (entry.statusAway fixed)
  replace total := total.trans (keep.parts statusParts)
  replace top1 := top1.trans top
  obtain ⟨stack, work, trail⟩ := entry.holds fixed total
  replace linked := fixed.linked.work fixed.ses work
  have canary := (fixed.ses.canary work).trans fixed.guard
  obtain ⟨pcT, r1, f1, m1, fs1⟩ := t1
  dsimp only at *
  subst pc1 tls1
  obtain ⟨-, t2, path2, pc2, tls2, regs2, mem2⟩ := exitStart linked r13 r15 (f := f1) (fs := fs1)
  rw [ite_eq_left rfl] at pc2
  obtain ⟨pcT, r2, f2, m2, fs2⟩ := t2
  dsimp only at *
  subst pc2 tls2 mem2 regs2
  obtain ⟨-, t2, path3, reached⟩ := exitOuter (old := 0) (room := 0) linked room top1 frame1 r15
    ((hit 336#64 8 0 cells (by simp [openCells, scriptCells])).trans (by simp [word]))
    (f := f2) (fs := fs2)
  replace path2 := path2.trans path3
  rw [ite_eq_left rfl] at reached
  obtain ⟨pc2, tls2, regs2, mem2⟩ := reached
  obtain ⟨pcT, r2, f2, m2, fs2⟩ := t2
  dsimp only at *
  subst pc2 tls2 mem2 regs2
  obtain ⟨-, t2, path3, reached⟩ := exitFree (old := 0) (room := 0) linked room top1 frame1
    (hit 288#64 8 0 cells (by simp [openCells, scriptCells]))
    ((hit 304#64 8 0 cells (by simp [openCells, scriptCells])).trans (by simp [word]))
    (f := f2) (fs := fs2)
  replace path2 := path2.trans path3
  rw [ite_eq_left rfl] at reached
  obtain ⟨pc2, tls2, -, frame2, value2, mem2⟩ := reached
  obtain ⟨pcT, r2, f2, m2, fs2⟩ := t2
  dsimp only at *
  subst pc2 tls2 mem2
  obtain ⟨-, t3, path3, pc3, top3, kept3, tls3, mem3, value3⟩ := exitFrame (g := E.g) linked room
    frame2 fixed.ses.tls canary (hit 1784#64 8 _ cells (by simp [openCells, openedCells]))
    (hit 1800#64 8 _ cells (by simp [openCells, openedCells, g3]))
    (hit 1808#64 8 _ cells (by simp [openCells, openedCells, g12]))
    (hit 1816#64 8 _ cells (by simp [openCells, openedCells, g13]))
    (hit 1824#64 8 _ cells (by simp [openCells, openedCells, g14]))
    (hit 1832#64 8 _ cells (by simp [openCells, openedCells, g15]))
    (hit 1840#64 8 _ cells (by simp [openCells, openedCells, g5]))
    (hit 1848#64 8 _ cells (by simp [openCells, openedCells])) fixed.user (f := f2)
  have whole : CheckedTrace p _ _ := path1.trans (path2.trans path3)
  exact .code (path.trans whole) (next t3 ⟨⟨pc3, top3, kept3, tls3, whole.direction.trans df⟩,
    by rw [value3, value2, r14]; rfl, mem3.symm ▸ status, fun _ eq => by cases eq; rfl,
    mem3.symm ▸ stack, entry.short, mem3.symm ▸ work, ⟨_, mem3.symm ▸ trail, fun _ h => h⟩⟩)

end BtcLean.Impl.ISA.X86.Interpreter
