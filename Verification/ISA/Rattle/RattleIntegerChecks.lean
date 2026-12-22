import RattleSignatureChecks
import RattleEncodingProcessor

/-!
  # Negative checks for the linked integer and policy instructions

  Change one operand or condition while keeping the original operation
  and instruction interval. Both decoders must lose the match.

  Checked claims:
  * Altering the register width, sign masks, padding jump, second
    INTEGER tag or policy bit breaks the corresponding rule.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

/-- The two decoders distinguish a narrower register test, an altered
sign mask on each integer and a changed first padding branch. -/
theorem integer_tests_rejected :
    changedRowRejected 179 179 0x40 = true ∧
    changedRowRejected 193 196 0x40 = true ∧
    changedRowRejected 207 207 0x7f = true ∧
    changedRowRejected 337 340 0x40 = true := by
  decide +kernel

/-- Neither decoder accepts an altered second tag, last sign mask
or policy bit as the original instruction. -/
theorem integer_policy_rejected :
    changedRowRejected 299 302 0x03 = true ∧
    changedRowRejected 384 386 0x40 = true ∧
    changedRowRejected 452 455 0x06 = true := by
  decide +kernel

#assert_axioms integer_tests_rejected
#assert_axioms integer_policy_rejected

end BtcLean.Impl.ISA.X86.Rattle
