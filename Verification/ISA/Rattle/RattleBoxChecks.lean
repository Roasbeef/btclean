import RattleSignatureChecks

/-!
  # Byte controls for the call and return

  Each mutation changes one linked byte while retaining the original
  instruction and bounds. Both decoders must independently reject the
  changed bytes as a match.

  Checked claims:
  * The descriptor, call and both epilogue shapes reject changed bytes.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

/-- Each of the six instructions building the object and its two
arguments rejects a change to a field, slot or pointer. -/
theorem descriptor_changes_rejected :
    changedRowRejected 1249 1254 0x21 = true ∧ changedRowRejected 1258 1261 0x75 = true ∧
    changedRowRejected 1265 1269 0x20 = true ∧ changedRowRejected 1270 1275 0x22 = true ∧
    changedRowRejected 1279 1282 0xbb = true ∧ changedRowRejected 1286 1290 0x18 = true := by
  decide +kernel

/-- Changing CALL to JMP, changing its displacement or changing the
post-call pointer register or table address breaks both matches. -/
theorem conversion_changes_rejected :
    changedRowRejected 1291 1291 0xe9 = true ∧ changedRowRejected 1291 1292 0xf1 = true ∧
    changedRowRejected 1296 1298 0xc1 = true ∧ changedRowRejected 1299 1302 0xc7 = true := by
  decide +kernel

/-- Both epilogue forms reject changed return instructions. The longer
epilogue also rejects changes to its stack adjustment, POP and NOP. -/
theorem error_return_changes_rejected :
    changedRowRejected 1306 1309 0x30 = true ∧ changedRowRejected 1310 1310 0x5b = true ∧
    changedRowRejected 1311 1311 0xc3 = true ∧ changedRowRejected 1312 1312 0x90 = true ∧
    changedRowRejected 292 292 0x90 = true := by
  decide +kernel

#assert_axioms descriptor_changes_rejected
#assert_axioms conversion_changes_rejected
#assert_axioms error_return_changes_rejected

end BtcLean.Impl.ISA.X86.Rattle
