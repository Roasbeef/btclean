import BtcLean.Impl.ISA.X86.InterpreterAnswer
import BtcLean.Impl.ISA.X86.InterpreterStackOpcode
import BtcLean.Impl.ISA.X86.InterpreterVerifyCode

/-!
  # OP_VERIFY on x86-64

  Checked claims:
  * `verifyRuns`: OP_VERIFY has the result of the reference. It removes a
    true element, fails with the status 10 on a false one and with the status
    17 on an empty stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (castToBool)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow}
  {u : State} {post : State → Prop}

/-- A true element is removed and the loop goes on. -/
private theorem verifyRemove (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 5177) u) (ended : u.regs 9 = nextPlace out rows + 24#64)
    (from_ : u.regs 7 = out)
    (next : Checking p H lib post S base start fs E mine k n (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have counted (v : State) (site : EvalSite fs E (evalEntry + 5223) v)
      (r0 : v.regs 0 = nextPlace out rows) (r7 : v.regs 7 = out)
      (stage : Stage H S base start E mine k v.mem n old room last out cap rows []) :
      Served p lib post v := by
    have linked := fixed.linked.work fixed.ses stage.work
    have alt := stage.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
    have altEnd := stage.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])
    have small := le_trans stage.stack.fits stage.stack.small
    obtain ⟨pc, r, f, m, fsV⟩ := v
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, r13, r15, r2, same⟩ := verifyCount
      (f := f) (fs := fsV) linked room' frame r7 r0 small alt altEnd
    exact .code path (next t old room last out cap rows ⟨pcT, topT.trans top, frameT.trans frame,
      scriptT.trans script, tlsT, path.direction.trans df⟩ r13 r15 r2 rfl (same.symm ▸ stage))
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨header, -, few, source, -, -⟩ := h.top fixed
  refine h.popped (os := []) (g := put u.regs 3 E.vec) (back := evalEntry + 5216)
    (Q := fun t => t.pc = evalEntry + 5223 ∧ t.fsBase = fs ∧ t.regs 4 = E.sp ∧
      t.regs 5 = u.regs 5 ∧ t.regs 12 = u.regs 12 ∧ t.regs 0 = nextPlace out rows ∧
      t.regs 7 = out) fixed site.direction (by decide) (by simp) (by simp) ?_ ?_ ?_
  · obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    exact verifyDrop linked room' top frame vecAt writeVec ended from_ source (h.topVec fixed)
      header.first header.stop
  · intro t dfT done _ stageT
    obtain ⟨pcT, tlsT, topT, frameT, scriptT, r0, r7⟩ := done
    exact counted t ⟨pcT, topT, frameT.trans site.frame, scriptT.trans site.script, tlsT, dfT⟩ r0
      r7 stageT
  · intro z siteZ _ stageZ
    have linkedZ := fixed.linked.work fixed.ses stageZ.work
    have firstZ := stageZ.stack.first
    have lastZ := stageZ.stack.last
    have keptZ := siteZ.kept
    rw [calleeSaved_all] at keptZ
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptZ
    obtain ⟨pc, r, f, m, fsV⟩ := z
    obtain ⟨pcE, top, -, tls, df⟩ := siteZ
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, pcT, tlsT, regs, r0, r7, same⟩ := verifyRemoved (f := f) (fs := fsV)
      linkedZ keptZ.1 readVec firstZ lastZ
    exact .code path (counted t ⟨pcT, (regs 4 (by decide) (by decide)).trans top,
      (regs 5 (by decide) (by decide)).trans (keptZ.2.1.trans site.frame),
      (regs 12 (by decide) (by decide)).trans (keptZ.2.2.1.trans site.script), tlsT,
      path.direction.trans df⟩ r0 r7 (same.symm ▸ stageZ))

/-- OP_VERIFY. -/
theorem verifyRuns : StackRuns 0 0x69 := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have site : EvalSite fs E (evalEntry + 5049) u := at_.site
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have errAt := h.cells (152#64, 8, E.err) (by simp [EvalCall.cells])
  have alt := h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd := h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])
  change StackHandled p H lib post S base start fs E mine k
    (Script.Interpreter.verifyTop .verify s) at done
  unfold Script.Interpreter.verifyTop at done
  rw [← at_.items] at done
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · obtain ⟨-, t, path, failed⟩ := verifyNothing (f := f) (fs := fsV) linked room' top frame vecAt
      readVec h.stack.first (h.stack.last.trans (by simp)) errAt alt altEnd fixed.errSome
      (err_write fixed)
    exact .code path (Failing.next (j := 0) done fixed h (script ▸ failed)
      (path.direction.trans df) (by decide))
  rw [stackItems_snoc] at done
  obtain ⟨header, last, few, source, -, short⟩ := h.top fixed
  have can := (h.topSpan fixed).1
  obtain ⟨-, t, path, pcT, tlsT, regs, r7, r9, same⟩ := verifyEnter (f := f) (fs := fsV) linked
    room' frame vecAt readVec h.stack.first last rfl few source header.first header.last short can
    header.data
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases yes : castToBool row.bytes = true
  · simp only [yes, ↓reduceIte] at pcT done
    exact verifyRemove fixed (same.symm ▸ h) ⟨pcT, (regs 4 (by decide)).trans top,
      (regs 5 (by decide)).trans frame, (regs 12 (by decide)).trans script, tlsT, dfT⟩ r9 r7 done
  · simp only [yes, Bool.false_eq_true, ↓reduceIte] at pcT done
    obtain ⟨pcU, q, g, m', fsU⟩ := t
    dsimp only at *
    subst pcT tlsT same
    obtain ⟨-, w, path2, failed⟩ := verifyFalse (f := g) (fs := fsU) linked room'
      ((regs 4 (by decide)).trans top) ((regs 5 (by decide)).trans frame) errAt alt altEnd
      fixed.errSome (err_write fixed)
    exact .code path2 (Failing.next (j := 0) done fixed h
      (((regs 12 (by decide)).trans script) ▸ failed) (path2.direction.trans dfT) (by decide))

end BtcLean.Impl.ISA.X86.Interpreter
