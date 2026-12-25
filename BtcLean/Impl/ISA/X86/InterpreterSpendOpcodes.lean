import BtcLean.Impl.ISA.X86.InterpreterCheckVerifyRuns
import BtcLean.Impl.ISA.X86.InterpreterTimelock

/-!
  # The opcodes that hash data or check the transaction on x86-64

  Checked claims:
  * `spendRuns`: OP_RIPEMD160, OP_SHA1, OP_SHA256, OP_HASH160, OP_HASH256,
    OP_CHECKSIG, OP_CHECKSIGVERIFY, OP_CHECKLOCKTIMEVERIFY and
    OP_CHECKSEQUENCEVERIFY have the contract that the loop asks for.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

set_option maxRecDepth 65536

/-- The five hash opcodes, the two checks of one signature and the two
timelock opcodes. -/
def spendOpcodes : List UInt8 := [0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xac, 0xad, 0xb1, 0xb2]

/-- Each of these handlers has the result of the reference and makes at most
22 requests for storage. -/
theorem spendRuns {op : UInt8} (listed : op ∈ spendOpcodes) : OpcodeRuns 22 op := by
  simp only [spendOpcodes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OpcodeRuns.more (StackRuns.opcode id ripemd160Runs) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id sha1Runs) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id sha256Runs) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id hashRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id hash256Runs) (by decide)
  · exact StackRuns.opcode id checkSigRuns
  · exact StackRuns.opcode id checkSigVerifyRuns
  · exact OpcodeRuns.more (StackRuns.opcode id checkLockTimeRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id checkSequenceRuns) (by decide)

end BtcLean.Impl.ISA.X86.Interpreter
