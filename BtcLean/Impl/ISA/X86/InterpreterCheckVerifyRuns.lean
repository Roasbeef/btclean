import BtcLean.Impl.ISA.Spend.CheckSigVerifyRule
import BtcLean.Impl.ISA.X86.InterpreterCheckVerify
import BtcLean.Impl.ISA.X86.InterpreterSimple

/-!
  # The loop's fact about CHECKSIGVERIFY on x86-64

  Checked claims:
  * `checkSigVerifyRuns`: the handler has the result of the reference on
    every stack that passed the size check.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

/-- OP_CHECKSIGVERIFY. -/
theorem checkSigVerifyRuns : EcdsaStackRuns 22 0xad := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post before around at_ _ done
  have h := at_.stage
  have site : EvalSite fs E (evalEntry + 3420) u := at_.site
  change StackHandled p H lib post S base start fs E mine k
    (Script.Interpreter.checkSig c true s) at done
  rcases two_rows rows with few | ⟨front, second, row, rfl⟩
  · unfold Script.Interpreter.checkSig at done
    rw [← at_.items] at done
    refine missingTwo (o := 3420) around.fixed h few (by decide) site ?_
    match rows, few with
    | [], _ => exact done
    | [_], _ => exact done
  · have stack := at_.items
    rw [stackItems_snoc, stackItems_snoc] at stack
    have ecdsa : c.sigVersion ≠ .tapscript := by
      intro eq
      rw [eq] at before
      cases before
    have code : Script.Interpreter.scriptCode c s = E.scriptCode := by
      rw [EvalCall.scriptCode, around.code, at_.separator]
      rfl
    rw [Spend.checkSigVerify_answer c s (around.checker before) ecdsa stack.symm, code] at done
    refine checkVerifyOpcode around.services.sha around.services.secp around.services.faithful
      around.services.answers around.fixed (around.spend before) at_.within h site at_.opcode ?_
    cases answer : Spend.checkSigAnswerBy c.flags ctx c.sigVersion E.scriptCode second.bytes
        row.bytes with
    | ok bit =>
      rw [answer] at done
      cases bit <;> exact done
    | error e =>
      obtain rfl := check_error answer
      rw [answer] at done
      exact done

end BtcLean.Impl.ISA.X86.Interpreter
