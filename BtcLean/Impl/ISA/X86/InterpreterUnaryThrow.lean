import BtcLean.Impl.ISA.Spend.NumberCases
import BtcLean.Impl.ISA.X86.InterpreterThrows
import BtcLean.Impl.ISA.X86.InterpreterUnary

/-!
  # A unary opcode with a number that is too long on x86-64

  Checked claims:
  * `unaryThrows`: the six unary arithmetic opcodes end the script with the
    status 1 if the operand has more than four bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState Opcode)
open BtcLean.Script.Interpreter (unary)

/-- The operand of a unary opcode is too long. -/
theorem unaryThrows {op : UInt8} (is : op ∈ unaryBytes) : StackThrows op := by
  intro p H F lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post throwing around at_ bad done
  have fixed := around.fixed
  have h := at_.stage
  obtain ⟨meaning, place⟩ := unaryMeaning is c data next s
  rw [meaning] at bad
  have site := at_.site
  rw [target, place] at site
  have few := at_.few
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  unfold unary at bad
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · simp [← at_.items, stackItems] at bad
  have items : s.stack = row.bytes :: stackItems front := by rw [← at_.items, stackItems_snoc]
  rw [items] at bad
  rcases Spend.readNumber_cases row.bytes with ⟨read, -⟩ | ⟨v, -, ok⟩
  · rw [List.length_append, List.length_singleton] at few
    obtain ⟨-, t, path, g, call, -, from_, -, one, g5, g12⟩ := unaryEnter (f := f) (fs := fsV)
      (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) top frame
      (h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells]))
      (span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)) h.stack.first
      (h.stack.last.trans (by simp)) (count := front.length) (by omega)
      (h.cells (67#64, 1, 0) (by simp [EvalCall.cells]))
    exact .code path ((h.changes fixed (link_changes call) (by decide) (by decide)).numberThrow
      throwing around.services.helpers fixed (by decide) call (path.direction.trans df)
      (i := front.length) (limit := 4) (by simp) from_ one (by simpa using read) g5
      (g12.trans script) done)
  · simp only [ok] at bad
    contradiction

end BtcLean.Impl.ISA.X86.Interpreter
