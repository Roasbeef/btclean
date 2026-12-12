import BtcLean.Impl.ISA.X86.Boundaries
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # Fork tokenizer boundaries on x86-64

  All displacements are evaluated from the end of the instruction.
  The call lists include slow paths and do not imply that every call
  is reachable from a represented script.

  Checked claims:
  * The scanner calls Next at its exact entry and has one stack-growth call.
  * Every local branch in both complete symbols targets an instruction start.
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

-- Truncate the first six-byte branch and the first unaligned vector store.
example : decodeAt (btcdAMD64Scan.extract 0 9) 4 = none ∧
    decodeAt (btcdAMD64Scan.extract 0 31) 28 = none := by decide +kernel

-- The first branch originally targets the stack-growth path at offset 142.
-- Moving it forward a byte places it inside the first spill.
example : checkBranches btcdAMD64ScanBase (btcdAMD64Scan.set! 6 0x85) = none := by
  decide +kernel

end BtcLean.Impl.ISA.X86
