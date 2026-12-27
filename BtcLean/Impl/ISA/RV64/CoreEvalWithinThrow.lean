import BtcLean.Impl.ISA.RV64.CoreEvalThrows
import BtcLean.Impl.ISA.RV64.CoreEvalWithin
import BtcLean.Impl.ISA.Spend.NumberCases

/-!
  # OP_WITHIN with a number that is too long on RV64

  Core reads the value, the lower bound and the upper bound in this order,
  as the reference does.

  Checked claims:
  * `withinThrows`: OP_WITHIN ends the script with the status 1 if one of
    the three operands has more than four bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (ExecState Opcode ScriptNum.read)
open BtcLean.Script.Interpreter (within)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {u : State} {post : State → Prop}
  {front : List StackRow} {value lower upper : StackRow}

/-- Three operands of which one is too long. -/
private theorem withinBad (throwing : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 3) u.mem n old room last out cap
      (front ++ [value] ++ [lower] ++ [upper]) [])
    (site : EvalSite E (evalEntry + 2978) u) (few : front.length ≤ 3999997)
    (bad : ∀ x low, ScriptNum.read false 4 value.bytes = some x →
      ScriptNum.read false 4 lower.bytes = some low → ScriptNum.read false 4 upper.bytes = none)
    (done : Failing p H lib post S base start E mine k 1) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have size : (front ++ [value] ++ [lower] ++ [upper]).length = front.length + 3 := by simp
  -- the value
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pc, link, to_, from_, minimal, largest, kept, ratio, same⟩ := withinEnter
    (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven
    h.stack.first (size ▸ h.stack.last) (by omega) (h.cells (104#64, 8, 0)
      (by simp [EvalCall.cells])) (fixed.third.now h.work) fixed.third.read
  rw [← same] at h
  refine .code path ?_
  cases readX : ScriptNum.read false 4 value.bytes with
  | none =>
    exact h.numberThrow throwing helpers fixed (by decide) pc link (i := front.length)
      (limit := 4) (by simp) from_ largest (hold.keep kept) (by simpa using readX) done
  | some x =>
  refine h.numberCall (vals := [(20, third)]) helpers fixed pc link
    (by decide) (by decide) (by decide) (by decide) to_ (i := front.length) (limit := 4) (v := x)
    (by simp) from_ minimal largest (by decide) (hold.keep kept) (by simpa [Regs] using ratio)
    (by decide) (by simpa using readX) fun w pc hold regs _ _ h => ?_
  clear to_ from_ minimal largest link path ratio kept
  -- the lower bound
  obtain ⟨pcW, r, m⟩ := w
  dsimp only at *
  subst pc
  have ratio : r 20 = third := regs (20, third) (by simp)
  obtain ⟨t, path, pc, link, to_, from_, minimal, largest, kept, same⟩ := withinSecond
    (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven
    h.stack.first (size ▸ h.stack.last) (by omega)
    (h.cells (104#64, 8, 0) (by simp [EvalCall.cells])) ratio
  rw [← same] at h
  refine .code path ?_
  replace hold := hold.keep fun j mem => kept j (List.mem_append_left _ mem)
  cases readL : ScriptNum.read false 4 lower.bytes with
  | none =>
    exact h.numberThrow throwing helpers fixed (by decide) pc link (i := front.length + 1)
      (limit := 4) (by simp) from_ largest hold (by simpa using readL) done
  | some low =>
  refine h.numberCall (vals := [(20, third)]) helpers fixed pc link
    (by decide) (by decide) (by decide) (by decide) to_ (i := front.length + 1)
    (limit := 4) (v := low) (by simp) from_ minimal largest (by decide) hold
    (by simpa [Regs] using (kept 20 (by decide)).trans ratio)
    (by decide) (by simpa using readL) fun w pc hold _ _ _ h => ?_
  clear to_ from_ minimal largest link path ratio kept
  -- the upper bound
  obtain ⟨pcW, r, m⟩ := w
  dsimp only at *
  subst pc
  obtain ⟨-, ended, fewer, -, -, -⟩ := h.top fixed
  obtain ⟨t, path, pc, link, -, from_, -, largest, kept, same⟩ := withinThird
    (fixed.linked.work fixed.ses h.work) room' hold.all.1 hold.all.2.2.2.1 readVec fixed.vecEven
    h.stack.first ended rfl fewer (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
  rw [← same] at h
  exact .code path (h.numberThrow throwing helpers fixed (by decide) pc link
    (i := (front ++ [value] ++ [lower]).length) (limit := 4) (by simp) from_ largest
    (hold.keep fun j mem => kept j (List.mem_append_left _ mem))
    (by simpa using bad x low readX readL) done)

/-- One operand of OP_WITHIN is too long. -/
theorem withinThrows : StackThrows 0xa5 := by
  intro p H F lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post throwing around at_ bad done
  have place : target 0xa5 = evalEntry + 2978 := by decide +kernel
  have site := at_.site
  rw [place] at site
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

end BtcLean.Impl.ISA.RV64.CoreEval
