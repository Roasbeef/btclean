import BtcLean.Impl.ISA.Spend.NumberCases
import BtcLean.Impl.ISA.X86.InterpreterThrows
import BtcLean.Impl.ISA.X86.InterpreterWithin

/-!
  # OP_WITHIN with a number that is too long on x86-64

  Core reads the value, the lower bound and the upper bound in this order,
  as the reference does.

  Checked claims:
  * `withinThrows`: OP_WITHIN ends the script with the status 1 if one of
    the three operands has more than four bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ExecState Opcode ScriptNum.read)
open BtcLean.Script.Interpreter (within)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {u : State} {post : State → Prop}
  {front : List StackRow} {value lower upper : StackRow}

/-- Three operands of which one is too long. -/
private theorem withinBad (throwing : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 3) u.mem n old room last out cap
      (front ++ [value] ++ [lower] ++ [upper]) [])
    (site : EvalSite fs E (evalEntry + 6197) u) (few : front.length ≤ 3999997)
    (bad : ∀ x low, ScriptNum.read false 4 value.bytes = some x →
      ScriptNum.read false 4 lower.bytes = some low → ScriptNum.read false 4 upper.bytes = none)
    (done : Failing p H lib post S base start fs E mine k 1) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have vecCell {heap : Memory} {rows' : List StackRow}
      (stage : Stage H S base start E mine (k + 3) heap n old room last out cap rows' []) :
      readLE heap (E.sp + 160#64) 8 = E.vec :=
    stage.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have size : (front ++ [value] ++ [lower] ++ [upper]).length = front.length + 3 := by simp
  -- the value
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, to_, from_, two, one, g3, g5, g12⟩ := withinEnter
    (f := f) (fs := fsV) (fixed.linked.work fixed.ses h.work) room' top frame (vecCell h) readVec
    h.stack.first (size ▸ h.stack.last) (by omega)
    (h.cells (67#64, 1, 0) (by simp [EvalCall.cells]))
  have h := h.changes fixed keep (by decide) (by decide)
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path ?_
  replace script := g12.trans script
  cases readX : ScriptNum.read false 4 value.bytes with
  | none =>
    exact h.numberThrow throwing helpers fixed (by decide) call (path.direction.trans df)
      (i := front.length) (limit := 4) (by simp) from_ one (by simpa using readX) g5 script done
  | some x =>
  refine h.numberCall helpers fixed call (path.direction.trans df)
    (by decide) (o := 240#64) (i := front.length) (limit := 4) (v := x) (by decide) (by decide)
    to_ (by simp) from_ two one (by decide) (by simpa using readX) fun w site _ _ h => ?_
  clear call keep path to_ from_ two one top frame df
  -- the lower bound
  have regs := calleeSaved_all.mp site.kept
  replace script := regs.2.2.1.trans script
  replace g3 := regs.1.trans g3
  replace g5 := regs.2.1.trans g5
  clear regs g12
  obtain ⟨pc, r, f, m, fsW⟩ := w
  obtain ⟨pcE, top, -, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, to_, from_, two, one, g3', g5', g12⟩ := withinSecond
    (f := f) (fs := fsW) (count := front.length) (fixed.linked.work fixed.ses h.work) room'
    top g5 g3 (vecCell h) readVec h.stack.first (size ▸ h.stack.last) (by omega)
  have h := h.changes fixed keep (by decide) (by decide)
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  refine .code path ?_
  replace script := g12.trans script
  cases readL : ScriptNum.read false 4 lower.bytes with
  | none =>
    exact h.numberThrow throwing helpers fixed (by decide) call (path.direction.trans df)
      (i := front.length + 1) (limit := 4) (by simp) from_ one (by simpa using readL) g5' script
      done
  | some low =>
  refine h.numberCall helpers fixed call (path.direction.trans df)
    (by decide) (o := 248#64) (i := front.length + 1) (limit := 4) (v := low) (by decide)
    (by decide) to_ (by simp) from_ two one (by decide) (by simpa using readL)
    fun w site _ _ h => ?_
  clear call keep path to_ from_ two one top df
  -- the upper bound
  have regs := calleeSaved_all.mp site.kept
  replace script := regs.2.2.1.trans script
  replace g3 := regs.1.trans g3'
  replace g5 := regs.2.1.trans g5'
  clear regs g12
  obtain ⟨pc, r, f, m, fsW⟩ := w
  obtain ⟨pcE, top, -, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, g, keep, call, -, from_, -, one, g5', g12⟩ := withinThird
    (f := f) (fs := fsW) (count := front.length) (fixed.linked.work fixed.ses h.work) room'
    top g5 g3 (vecCell h) readVec h.stack.first (size ▸ h.stack.last) (by omega)
  have h := h.changes fixed keep (by decide) (by decide)
  have h := h.changes fixed (link_changes call) (by decide) (by decide)
  exact .code path (h.numberThrow throwing helpers fixed (by decide) call (path.direction.trans df)
    (i := front.length + 2) (limit := 4) (by simp) from_ one
    (by simpa using bad x low readX readL) g5' (g12.trans script) done)

/-- One operand of OP_WITHIN is too long. -/
theorem withinThrows : StackThrows 0xa5 := by
  intro p H F lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post throwing around at_ bad done
  have site := at_.site
  rw [target, withinPlace] at site
  have few := at_.few
  have meaning : Script.Interpreter.execute c data next (Opcode.ofByte 0xa5) s = within s := rfl
  rw [meaning] at bad
  unfold within at bad
  rcases three_rows rows with one | ⟨front, value, lower, upper, rfl⟩
  · rw [← at_.items] at bad
    match rows, one with
    | [], _ => simp [stackItems] at bad
    | [_], _ => simp [stackItems] at bad
    | [_, _], _ => simp [stackItems] at bad
  have items : s.stack = upper.bytes :: lower.bytes :: value.bytes :: stackItems front := by
    rw [← at_.items, stackItems_snoc, stackItems_snoc, stackItems_snoc]
  rw [items] at bad
  simp only [List.length_append, List.length_singleton] at few
  refine withinBad throwing around.services.helpers around.fixed at_.stage site (by omega)
    (fun x low readX readL => ?_) done
  rcases Spend.readNumber_cases upper.bytes with ⟨read, -⟩ | ⟨v, -, ok⟩
  · exact read
  · simp only [Script.Interpreter.readNumber, readX, readL] at bad
    unfold Script.Interpreter.readNumber at ok
    simp only [ok] at bad
    contradiction

end BtcLean.Impl.ISA.X86.Interpreter
