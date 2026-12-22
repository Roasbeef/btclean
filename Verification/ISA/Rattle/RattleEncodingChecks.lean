import RattleEncodingObserved
import RattleSignatureChecks

/-!
  # Negative checks for the linked guard, frame and returns

  One byte of each original instruction changes. The expected
  operation and interval remain those of the mapped symbol.

  Checked claims:
  * Both dialects reject a changed guard address, branch or frame operation.
  * Both reject changed result words, stack release, POP and either RET.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Neither dialect matches the original guard or frame instructions
after a one-byte change of their selected operands or condition. -/
theorem frame_changes_rejected :
    changedRowRejected 0 3 0x08 = true ∧ changedRowRejected 4 5 0x82 = true ∧
    changedRowRejected 10 10 0x53 = true ∧ changedRowRejected 11 13 0xe3 = true ∧
    changedRowRejected 14 17 0x20 = true ∧ changedRowRejected 18 22 0x38 = true := by
  decide +kernel

/-- Changing the two result registers, stack increment or frame-pointer
destination breaks both matches to the original instructions. -/
theorem nil_changes_rejected :
    changedRowRejected 1313 1314 0xc9 = true ∧ changedRowRejected 1315 1316 0xc0 = true ∧
    changedRowRejected 1317 1320 0x20 = true ∧ changedRowRejected 1321 1321 0x5b = true := by
  decide +kernel

/-- Replacing either near return with NOP breaks its match in both dialects. -/
theorem return_changes_rejected :
    changedRowRejected 1322 1322 0x90 = true ∧
    changedRowRejected 1332 1332 0x90 = true := by
  decide +kernel

#assert_axioms frame_changes_rejected
#assert_axioms nil_changes_rejected
#assert_axioms return_changes_rejected

end BtcLean.Impl.ISA.X86.Rattle
