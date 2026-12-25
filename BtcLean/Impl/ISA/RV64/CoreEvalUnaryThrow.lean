import BtcLean.Impl.ISA.RV64.CoreEvalThrows
import BtcLean.Impl.ISA.RV64.CoreEvalUnary
import BtcLean.Impl.ISA.Spend.NumberCases

/-!
  # A unary opcode with a number that is too long on RV64

  Checked claims:
  * `unaryThrows`: the six unary arithmetic opcodes end the script with the
    status 1 if the operand has more than four bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (Context ExecState Opcode)
open BtcLean.Script.Interpreter (unary)
open CoreSpend

set_option maxRecDepth 65536

/-- The operand of a unary opcode is too long. -/
theorem unaryThrows {op : UInt8} (is : op ∈ unaryBytes) : StackThrows op := by
  intro p H F lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post throwing around at_ bad done
  have fixed := around.fixed
  have h := at_.stage
  obtain ⟨meaning, place⟩ := unaryMeaning is c data next s
  rw [meaning] at bad
  have site := at_.site
  rw [target, place] at site
  have few := at_.few
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  unfold unary at bad
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · simp [← at_.items, stackItems] at bad
  have items : s.stack = row.bytes :: stackItems front := by rw [← at_.items, stackItems_snoc]
  rw [items] at bad
  rcases Spend.readNumber_cases row.bytes with ⟨read, -⟩ | ⟨v, -, ok⟩
  · obtain ⟨-, ended, fewer, -, -, -⟩ := h.top fixed
    obtain ⟨t, path, pc, link, -, from_, -, largest, kept, same⟩ := unaryEnter
      (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold.all.1
      hold.all.2.2.2.1 (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩) fixed.vecEven
      h.stack.first ended rfl fewer (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
    rw [← same] at h
    exact .code path (h.numberThrow throwing around.services.helpers fixed (by decide) pc link
      (i := front.length) (limit := 4) (by simp) from_ largest (hold.keep kept)
      (by simpa using read) done)
  · simp only [ok] at bad
    contradiction

end BtcLean.Impl.ISA.RV64.CoreEval
