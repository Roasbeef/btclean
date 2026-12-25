import BtcLean.Impl.ISA.RV64.CoreEvalDropRun
import BtcLean.Impl.ISA.RV64.CoreEvalVerifyCode

/-!
  # OP_VERIFY on RV64

  Checked claims:
  * `verifyRuns`: OP_VERIFY has the result of the reference. It removes a
    true element, fails with the status 10 on a false one and with the status
    17 on an empty stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {rows : List StackRow} {row : StackRow}
  {u : State} {post : State → Prop}

/-- A true element is removed and the loop goes on. -/
private theorem verifyRemove (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) [])
    (site : EvalSite E (evalEntry + 4378) u) (r17 : u.regs 17 = nextPlace out rows + 24#64)
    (r16 : u.regs 16 = out)
    (next : Checking p H lib post S base start E mine k n (stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have write := span_part fixed.ses.write fixed.inside fixed.ses.gap
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨header, -, few, source, -, -⟩ := h.top fixed
  refine h.shortened fixed hold (by decide) (verifyDrop linked hold.all.2.2.2.1 write
    fixed.vecEven r17 r16 source (place_even h.even rows) (h.topVec fixed) header.first
    header.stop) ?_ ?_
  · rintro ⟨pc, q, m'⟩ ⟨pcT, r15, r16⟩ hold stage
    dsimp only at *
    subst pcT
    exact Checking.done stage hold (verifyCounted (fixed.linked.work fixed.ses stage.work) room'
      hold.all.1 r16 r15 (by omega) (stage.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (stage.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) (fixed.third.now stage.work)
      fixed.third.read) next
  · rintro ⟨pc, q, m'⟩ pcT hold stage
    dsimp only at *
    subst pcT
    exact Checking.done stage hold (verifyRemoved (fixed.linked.work fixed.ses stage.work) room'
      hold.all.1 hold.all.2.2.2.1 read fixed.vecEven stage.stack.first stage.stack.last (by omega)
      (stage.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
      (stage.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) (fixed.third.now stage.work)
      fixed.third.read) next

/-- OP_VERIFY. -/
theorem verifyRuns : StackRuns 0 0x69 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have site : EvalSite E (evalEntry + 4282) u := at_.site
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have read := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeErr : DataAccess p.writable E.err 4 := err_write fixed
  have alt := h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd := h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])
  change StackHandled p H lib post S base start E mine k
    (Script.Interpreter.verifyTop .verify s) at done
  unfold Script.Interpreter.verifyTop at done
  rw [← at_.items] at done
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have regs := hold.all
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · obtain ⟨t, path, failed⟩ := verifyNothing linked room' regs.2.2.2.1 read fixed.vecEven
      h.stack.first (h.stack.last.trans (by simp)) regs.1 regs.2.2.2.2.2.1 alt altEnd fixed.errSome
      writeErr
    exact .code path (Failing.next (j := 0) done fixed h hold failed (by decide))
  rw [stackItems_snoc] at done
  obtain ⟨header, ended, few, source, -, short⟩ := h.top fixed
  obtain ⟨⟨pc, q, m'⟩, path, pcT, kept, r16, r17, same⟩ := verifyTest linked regs.2.2.2.1 read
    fixed.vecEven h.stack.first ended rfl few source (place_even h.even front) header.first
    header.last short (h.topSpan fixed).1 header.data
  dsimp only at *
  subst same
  have hold' := hold.keep kept
  refine .code path ?_
  by_cases yes : castToBool row.bytes = true
  · simp only [yes, ↓reduceIte] at pcT done
    exact verifyRemove fixed h ⟨pcT, hold'⟩ r17 r16 done
  · simp only [yes, Bool.false_eq_true, ↓reduceIte] at pcT done
    subst pcT
    obtain ⟨w, more, failed⟩ := verifyFalse linked room' hold'.all.1 hold'.all.2.2.2.2.2.1 alt
      altEnd fixed.errSome writeErr
    exact .code more (Failing.next (j := 0) done fixed h hold' failed (by decide))

end BtcLean.Impl.ISA.RV64.CoreEval
