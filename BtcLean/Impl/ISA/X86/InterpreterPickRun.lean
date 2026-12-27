import BtcLean.Impl.ISA.X86.InterpreterPickOperand

/-!
  # OP_PICK on x86-64

  Checked claims:
  * `pickRuns`: OP_PICK has the result of the reference with at most three
    requests for storage. If an element is missing or the number is out of
    range it fails with the status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

/-- OP_PICK. -/
theorem pickRuns : StackGrows 3 0x79 := by
  refine StackGrows.pickOrRoll (roll := false) (by decide) (fun _ _ _ _ => rfl) ?_
  intro p H lib S base start fs E mine k n old room last out cap front tail row u post fixed h site
    ready cell few done
  refine (SaveSite.of (pickFirst (Nat.succ_pos tail.length)) pickFirstGot
    (pickFirstHold (Nat.succ_pos _)) pickFirstBack pickFirstFinish (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (by decide) (by decide)) fixed h rfl (Nat.zero_le _)
    (by simp) site ready cell fun v t h site r13 => ?_
  exact pickPushed fixed (h.ready (by simp)) (h.stage.short row (by simp)) (by simp; omega) site r13
    done

end BtcLean.Impl.ISA.X86.Interpreter
