import BtcLean.Impl.ISA.X86.Boundaries
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # Tokenizer and scanner boundaries on x86-64

  All displacements are evaluated from the end of the instruction.
  The call lists include slow paths and do not imply that every call
  is reachable from a represented script.

  Checked claims:
  * The scanner calls Next at its exact entry and has one stack-growth call.
  * Core's sigop counter calls GetScriptOp at its exact entry.
  * Every local branch in all four complete symbols targets an instruction start.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 16384

/-- All 47 scanner instructions decode, its jumps land on instruction
boundaries, and its calls target Next and the stack-growth stub. -/
theorem scan_boundaries : checkBranches btcdAMD64ScanBase btcdAMD64Scan =
    some (47, [Int.ofNat btcdAMD64NextBase.toNat, 0x48e880]) := by
  decide +kernel

/-- All 304 instructions in Next decode, every jump targets an instruction
start, and the 26 direct calls have these destinations in address order. -/
theorem next_boundaries : checkBranches btcdAMD64NextBase btcdAMD64Next =
    some (304, [0x490220, 0x490200, 0x490200, 0x46dbc0, 0x41de00, 0x490200, 0x46dbc0,
      0x41de00, 0x490200, 0x490200, 0x490200, 0x41de00, 0x490200, 0x46dbc0,
      0x41de00, 0x490200, 0x4905a0, 0x4905a0, 0x4905a0, 0x4905a0, 0x4905a0,
      0x4883e0, 0x4905a0, 0x4905a0, 0x4905a0, 0x48e880]) := by
  decide +kernel

/-- Core's 183 GetScriptOp instructions decode through the last byte.
The four calls are listed in address order and all jumps stay local. -/
theorem getOp_boundaries : checkBranches coreAMD64GetOpBase coreAMD64GetOp =
    some (183, [Int.ofNat coreAMD64OperatorNewBase.toNat, Int.ofNat coreAMD64SizedDeleteBase.toNat,
      0x59c40, 0x1427ec]) := by
  decide +kernel

/-- The 75-instruction sigop counter calls the pinned GetScriptOp and
the stack failure stub. All jumps land on instruction boundaries. -/
theorem sigOps_boundaries : checkBranches coreAMD64SigOpsBase coreAMD64SigOps =
    some (75, [Int.ofNat coreAMD64GetOpBase.toNat, 0x59c40]) := by
  decide +kernel

-- Reject an incomplete SIB byte store, AH as a low register, an
-- unsupported operand-size override and a truncated multi-byte NOP.
example : decodeExact [0x88, 0x0c] = none ∧ decodeExact [0x88, 0x20] = none ∧
    decodeExact [0x66, 0x03, 0x36] = none ∧
    decodeExact [0x66, 0x0f, 0x1f, 0x44, 0x00] = none := by decide +kernel

-- Truncate the first six-byte branch and the first unaligned vector store.
example : decodeAt (btcdAMD64Scan.extract 0 9) 4 = none ∧
    decodeAt (btcdAMD64Scan.extract 0 31) 28 = none := by decide +kernel

-- The first branch originally targets the stack-growth path at offset 142.
-- Moving it forward a byte places it inside the first spill.
example : checkBranches btcdAMD64ScanBase (btcdAMD64Scan.set! 6 0x85) = none := by
  decide +kernel

end BtcLean.Impl.ISA.X86
