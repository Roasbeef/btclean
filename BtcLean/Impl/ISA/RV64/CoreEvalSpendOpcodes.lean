import BtcLean.Impl.ISA.RV64.CoreEvalCheck
import BtcLean.Impl.ISA.RV64.CoreEvalHash
import BtcLean.Impl.ISA.RV64.CoreEvalTimelock

/-!
  # The opcodes that hash data or check the transaction on RV64

  Checked claims:
  * `spendRuns`: OP_RIPEMD160, OP_SHA1, OP_SHA256, OP_HASH160, OP_HASH256,
    OP_CHECKSIG, OP_CHECKSIGVERIFY, OP_CHECKLOCKTIMEVERIFY and
    OP_CHECKSEQUENCEVERIFY have the contract that the loop asks for.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

set_option maxRecDepth 65536

/-- The five hash opcodes, the two checks of one signature and the two
timelock opcodes. -/
def spendOpcodes : List UInt8 := [0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xac, 0xad, 0xb1, 0xb2]

/-- The most requests for storage that an opcode of the list makes. -/
def spendCost (op : UInt8) : Nat :=
  if op = 0xac ∨ op = 0xad then 23 else if op = 0xb1 ∨ op = 0xb2 then 0 else 3

/-- Each of these handlers has the result of the reference. -/
theorem spendRuns {op : UInt8} (listed : op ∈ spendOpcodes) : OpcodeRuns (spendCost op) op := by
  simp only [spendOpcodes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact StackRuns.opcode id ripemd160Runs
  · exact StackRuns.opcode id sha1Runs
  · exact StackRuns.opcode id sha256Runs
  · exact StackRuns.opcode id hashRuns
  · exact StackRuns.opcode id hash256Runs
  · exact StackRuns.opcode id checkSigRuns
  · exact StackRuns.opcode id checkSigVerifyRuns
  · exact StackRuns.opcode id checkLockTimeRuns
  · exact StackRuns.opcode id checkSequenceRuns

end BtcLean.Impl.ISA.RV64.CoreEval
