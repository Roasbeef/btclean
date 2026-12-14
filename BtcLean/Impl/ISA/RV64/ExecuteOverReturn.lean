import BtcLean.Impl.ISA.RV64.ExecuteOverCount

/-!
  # RV64 btcd returns after an operation count error

  The intermediate callers forward a nonnil error without invoking
  the alternate stack drop or final condition check.

  Checked claims:
  * The opcode method, Step and execution loop return the boxed
    error to the public wrapper through their saved links.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp vm ra main : Word}

/-- The opcode method returns the converted error as an interface. -/
theorem leaveOver (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64ExecuteOpcodeBase + 402, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 72 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 = r 10) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- Step forwards a nonnil error from executeOpcode. -/
theorem leaveStepError (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (fail : r 10 = btcdRV64ErrorITabBase)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64EngineStepBase + 214, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 256 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 = r 11) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [fail, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, saved]
  simpa [fail, link] using even

/-- The execution loop forwards the error from Step to the wrapper. -/
theorem leaveLoopError (mapped : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (ex : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (fail : r 11 = btcdRV64ErrorITabBase)
    (top : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64ExecuteLoopBase + 40, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 24 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 = r 12) := by
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [fail, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, saved]
  simpa [fail, link] using even

end BtcLean.Impl.ISA.RV64.Execute
