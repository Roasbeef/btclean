import RattleTruncatedStoreStep
import RattleTruncatedEvalExit

/-!
  # Changed bytes between the failed reader and interpreter RET

  The original instruction, width and start are fixed in each test.
  Every one of the thirty cycles has an individual changed-byte check.

  Checked claims:
  * Both Rattle decoders distinguish every changed row from the
    original operation, including the exact address and status value.
-/

open X86
namespace BtcLean.Impl.ISA.X86.Rattle

set_option maxRecDepth 65536

/-- Both processors accept the pinned operation at its original
length and distinguish the changed bytes at the same offset. -/
def truncatedEvalChange (atPC pos : Nat) (v : Byte) : Bool :=
  let code := if atPC < 2137 then Eval.body else badOpcodeCode
  let start := if atPC < 2137 then 0 else 2137
  let off := atPC - start
  (decodeAt code off).any fun (op, n) =>
    let changed := code.set! (pos - start) v
    let rule := if atPC = 2170 then badOpcodeOK else
      if 1438 ≤ atPC ∧ atPC < 1457 then coreDispatch else spendOK
    covers rule code intel off (off + n) op && covers rule code amd off (off + n) op &&
      !covers rule changed intel off (off + n) op &&
      !covers rule changed amd off (off + n) op

/-- Both decoders distinguish the saved result, tested register,
jump condition and handler displacement. -/
theorem truncated_eval_test_changes :
    truncatedEvalChange 533 535 0xc4 = true ∧
    truncatedEvalChange 536 537 0xc9 = true ∧
    truncatedEvalChange 538 539 0x85 = true ∧
    truncatedEvalChange 538 540 0x38 = true := by
  decide +kernel

/-- Both decoders distinguish the slot, alternate stack bounds,
verdict register and the branch around the store. -/
theorem truncated_eval_handler_changes :
    truncatedEvalChange 2137 2140 0x70 = true ∧
    truncatedEvalChange 2144 2147 0x18 = true ∧
    truncatedEvalChange 2151 2153 0xff = true ∧
    truncatedEvalChange 2154 2157 0x10 = true ∧
    truncatedEvalChange 2161 2163 0xc9 = true ∧
    truncatedEvalChange 2164 2165 0x85 = true ∧
    truncatedEvalChange 2164 2166 0xc7 = true := by
  decide +kernel

/-- Changing the store width, address register, status or return
jump breaks the original match on each processor. -/
theorem truncated_eval_status_changes :
    truncatedEvalChange 2170 2170 0xc6 = true ∧
    truncatedEvalChange 2170 2171 0x01 = true ∧
    truncatedEvalChange 2170 2172 0x10 = true ∧
    truncatedEvalChange 2170 2175 0x01 = true ∧
    truncatedEvalChange 2176 2177 0xba = true := by
  decide +kernel

/-- Changing a comparison, a temporary slot or a branch
changes the operation on both processors. -/
theorem truncated_eval_cleanup_changes :
    truncatedEvalChange 1344 1346 0xfc = true ∧
    truncatedEvalChange 1347 1347 0x75 = true ∧
    truncatedEvalChange 1388 1390 0xf6 = true ∧
    truncatedEvalChange 1391 1391 0x75 = true ∧
    truncatedEvalChange 1411 1414 0xf8 = true ∧
    truncatedEvalChange 1418 1420 0xf6 = true ∧
    truncatedEvalChange 1421 1421 0x75 = true := by
  decide +kernel

/-- A different saved guard, thread segment or field, condition
or target changes the operation on both processors. -/
theorem truncated_eval_guard_changes :
    truncatedEvalChange 1438 1441 0xd0 = true ∧
    truncatedEvalChange 1442 1442 0x65 = true ∧
    truncatedEvalChange 1442 1447 0x30 = true ∧
    truncatedEvalChange 1451 1452 0x84 = true ∧
    truncatedEvalChange 1451 1453 0xb7 = true := by
  decide +kernel

/-- Changing the restored stack address, answer width or
source register breaks the match on both processors. -/
theorem truncated_eval_answer_changes :
    truncatedEvalChange 1457 1460 0xd0 = true ∧
    truncatedEvalChange 1461 1461 0x4c = true ∧
    truncatedEvalChange 1461 1463 0xe8 = true := by
  decide +kernel

/-- Both processors distinguish a different destination for
every POP or a NOP in place of RET. -/
theorem truncated_eval_restore_changes :
    truncatedEvalChange 1464 1464 0x5d = true ∧
    truncatedEvalChange 1465 1466 0x5d = true ∧
    truncatedEvalChange 1467 1468 0x5e = true ∧
    truncatedEvalChange 1469 1470 0x5f = true ∧
    truncatedEvalChange 1471 1472 0x58 = true ∧
    truncatedEvalChange 1473 1473 0x5b = true ∧
    truncatedEvalChange 1474 1474 0x90 = true := by
  decide +kernel

#assert_axioms truncatedEvalChange
#assert_axioms truncated_eval_test_changes
#assert_axioms truncated_eval_handler_changes
#assert_axioms truncated_eval_status_changes
#assert_axioms truncated_eval_cleanup_changes
#assert_axioms truncated_eval_guard_changes
#assert_axioms truncated_eval_answer_changes
#assert_axioms truncated_eval_restore_changes

end BtcLean.Impl.ISA.X86.Rattle
