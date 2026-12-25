import BtcLean.Impl.ISA.X86.InterpreterAnswer
import BtcLean.Impl.ISA.X86.InterpreterDropCode
import BtcLean.Impl.ISA.X86.InterpreterShort
import BtcLean.Impl.ISA.X86.InterpreterStackOpcode
import BtcLean.Impl.ISA.X86.InterpreterTwoDropCode

/-!
  # OP_DROP and OP_2DROP on x86-64

  Checked claims:
  * `removeTop`: the code that OP_DROP and OP_2DROP share removes the top
    element and reaches the size check.
  * `dropRuns` and `twoDropRuns`: both opcodes have the result of the
    reference. If an element is missing they fail with the status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow}
  {u : State} {post : State → Prop}

/-- The top element is removed and the loop goes on. -/
theorem removeTop (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 3929) u) (ended : u.regs 2 = nextPlace out rows + 24#64)
    (from_ : u.regs 1 = out)
    (next : Checking p H lib post S base start fs E mine k n (stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have counted (v : State) (site : EvalSite fs E (evalEntry + 3972) v)
      (r0 : v.regs 0 = nextPlace out rows) (r1 : v.regs 1 = out)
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
    obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, r13, r15, r2, same⟩ := dropCounted
      (f := f) (fs := fsV) linked room' frame r1 r0 small alt altEnd
    exact .code path (next t old room last out cap rows ⟨pcT, topT.trans top, frameT.trans frame,
      scriptT.trans script, tlsT, path.direction.trans df⟩ r13 r15 r2 rfl (same.symm ▸ stage))
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨header, -, few, source, -, -⟩ := h.top fixed
  refine h.popped (os := []) (g := put u.regs 3 E.vec) (back := evalEntry + 3965)
    (Q := fun t => t.pc = evalEntry + 3972 ∧ t.fsBase = fs ∧ t.regs 4 = E.sp ∧
      t.regs 5 = u.regs 5 ∧ t.regs 12 = u.regs 12 ∧ t.regs 0 = nextPlace out rows ∧
      t.regs 1 = out) fixed site.direction (by decide) (by simp) (by simp) ?_ ?_ ?_
  · obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    exact dropLast linked room' top frame vecAt writeVec ended from_ source (h.topVec fixed)
      header.first header.stop
  · intro t dfT done _ stageT
    obtain ⟨pcT, tlsT, topT, frameT, scriptT, r0, r1⟩ := done
    exact counted t ⟨pcT, topT, frameT.trans site.frame, scriptT.trans site.script, tlsT, dfT⟩ r0
      r1 stageT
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
    obtain ⟨-, t, path, pcT, tlsT, regs, r0, r1, same⟩ := dropRemoved (f := f) (fs := fsV)
      linkedZ keptZ.1 readVec firstZ lastZ
    exact .code path (counted t ⟨pcT, (regs 4 (by decide) (by decide)).trans top,
      (regs 5 (by decide) (by decide)).trans (keptZ.2.1.trans site.frame),
      (regs 12 (by decide) (by decide)).trans (keptZ.2.2.1.trans site.script), tlsT,
      path.direction.trans df⟩ r0 r1 (same.symm ▸ stageZ))

/-- OP_DROP. -/
theorem dropRuns : StackRuns 0 0x75 := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have site : EvalSite fs E (evalEntry + 5578) u := at_.site
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  change StackHandled p H lib post S base start fs E mine k
    (Script.Interpreter.applyShuffle .drop s) at done
  unfold Script.Interpreter.applyShuffle at done
  rw [← at_.items] at done
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · obtain ⟨-, t, path, failed⟩ := dropNothing (f := f) (fs := fsV) linked room' top frame vecAt
      readVec h.stack.first (h.stack.last.trans (by simp))
      (h.cells (152#64, 8, E.err) (by simp [EvalCall.cells]))
      (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
    exact .code path (Failing.next (j := 0) done fixed h (script ▸ failed)
      (path.direction.trans df) (by decide))
  · rw [stackItems_snoc] at done
    obtain ⟨-, last, few, -⟩ := h.top fixed
    obtain ⟨-, t, path, pcT, tlsT, regs, r1, r2, same⟩ := dropEnter (f := f) (fs := fsV) linked
      room' frame vecAt readVec h.stack.first last rfl few
    exact .code path (removeTop fixed (same.symm ▸ h) ⟨pcT, (regs 4 (by decide) (by decide)
      (by decide)).trans top, (regs 5 (by decide) (by decide) (by decide)).trans frame,
      (regs 12 (by decide) (by decide) (by decide)).trans script, tlsT,
      path.direction.trans df⟩ r2 r1 done)

/-- OP_2DROP. -/
theorem twoDropRuns : StackRuns 0 0x6d := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have site : EvalSite fs E (evalEntry + 3838) u := at_.site
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  change StackHandled p H lib post S base start fs E mine k
    (Script.Interpreter.applyShuffle .twoDrop s) at done
  unfold Script.Interpreter.applyShuffle at done
  rw [← at_.items] at done
  rcases two_rows rows with few | ⟨front, second, row, rfl⟩
  · obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, failed⟩ := twoDropShort (f := f) (fs := fsV) linked room' top frame vecAt
      readVec h.stack.first h.stack.last few
      (h.cells (152#64, 8, E.err) (by simp [EvalCall.cells]))
      (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
    have done : Failing p H lib post S base start fsV E mine k 17 := by
      match rows, few with
      | [], _ => exact done
      | [_], _ => exact done
    exact .code path (Failing.next (j := 0) done fixed h (script ▸ failed)
      (path.direction.trans df) (by decide))
  rw [stackItems_snoc, stackItems_snoc] at done
  have up : nextPlace out (front ++ [second]) = nextPlace out front + 24#64 := by
    rw [nextPlace, nextPlace, BitVec.add_assoc, List.length_append, List.length_singleton]
    exact congrArg (out + ·) (Counts.add (24 * front.length) 24).symm
  obtain ⟨header, last, few, source, -, -⟩ := h.top fixed
  rw [List.length_append, List.length_singleton] at few
  have firstTop := header.first
  have stopTop := header.stop
  have apart := h.topVec fixed
  rw [up] at last source firstTop stopTop apart
  refine h.popped (os := []) (g := put u.regs 3 E.vec) (back := evalEntry + 3913)
    (Q := fun t => t.pc = evalEntry + 3929 ∧ t.fsBase = fs ∧ t.regs 4 = E.sp ∧
      t.regs 5 = u.regs 5 ∧ t.regs 12 = u.regs 12 ∧ t.regs 2 = nextPlace out front + 24#64 ∧
      t.regs 1 = out) fixed site.direction (by decide) (by simp) (by simp) ?_ ?_ ?_
  · obtain ⟨pc, r, f, m, fsV⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    rw [up]
    exact twoDropFirst linked room' top frame vecAt readVec writeVec h.stack.first
      (last.trans (by rw [BitVec.add_assoc]; rfl)) rfl (by omega) source apart firstTop stopTop
  · intro t dfT done' _ stageT
    obtain ⟨pcT, tlsT, topT, frameT, scriptT, r2, r1⟩ := done'
    exact removeTop fixed stageT ⟨pcT, topT, frameT.trans site.frame, scriptT.trans site.script,
      tlsT, dfT⟩ r2 r1 done
  · intro z siteZ _ stageZ
    have linkedZ := fixed.linked.work fixed.ses stageZ.work
    have firstZ := stageZ.stack.first
    obtain ⟨-, lastZ, fewZ, -⟩ := stageZ.top fixed
    have keptZ := siteZ.kept
    rw [calleeSaved_all] at keptZ
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptZ
    obtain ⟨pc, r, f, m, fsV⟩ := z
    obtain ⟨pcE, top, -, tls, df⟩ := siteZ
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, pcT, tlsT, regs, r2, r1, same⟩ := twoDropBetween (f := f) (fs := fsV)
      linkedZ keptZ.1 readVec firstZ lastZ rfl fewZ
    exact .code path (removeTop fixed (same.symm ▸ stageZ) ⟨pcT, (regs 4 (by decide)
      (by decide)).trans top, (regs 5 (by decide) (by decide)).trans (keptZ.2.1.trans site.frame),
      (regs 12 (by decide) (by decide)).trans (keptZ.2.2.1.trans site.script), tlsT,
      path.direction.trans df⟩ r2 r1 done)

end BtcLean.Impl.ISA.X86.Interpreter
