import BtcLean.Impl.ISA.RV64.CoreEvalPickOperand

/-!
  # OP_PICK on RV64

  Checked claims:
  * `pickRuns`: OP_PICK has the result of the reference with at most three
    requests for storage. If an element is missing or the number is out of
    range it fails with the status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

/-- OP_PICK. -/
theorem pickRuns : StackGrows 3 0x79 := by
  refine StackGrows.pickOrRoll (roll := false) (by decide +kernel) (fun _ _ _ _ => rfl) ?_
  intro p H lib S base start cell E mine k n old room last out cap front tail row u post fixed h
    site opcode few done
  have short := h.stage.short row (by simp)
  have size : (front ++ row :: tail).length = front.length + (tail.length + 1) := by simp
  refine h.save (slot := 696#64) fixed (.row (row := row) front.length (by simp)) short (by decide)
    (by simp) (pickSave (Nat.succ_pos tail.length) rfl size short site) fun v t site h op => ?_
  obtain ⟨w, path, same, site⟩ := pickTurn (roll := false) (h.stage.body fixed) site
    (op.trans opcode)
  refine .code path ?_
  rw [← same] at h
  refine pickPushed fixed (h.ready (by simp)) short (by omega) ⟨site.1, fun w own => site.2 w ?_⟩
    done
  rw [h.stage.stack.last] at own
  simp only [List.mem_cons] at own ⊢
  tauto

end BtcLean.Impl.ISA.RV64.CoreEval
