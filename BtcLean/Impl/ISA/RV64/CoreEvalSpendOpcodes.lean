import BtcLean.Impl.ISA.RV64.CoreEvalCheck
import BtcLean.Impl.ISA.RV64.CoreEvalHash
import BtcLean.Impl.ISA.RV64.CoreEvalTimelock

/-!
  # The opcodes that hash data or check the transaction on RV64

  Checked claims:
  * `dataRuns`: OP_RIPEMD160, OP_SHA1, OP_SHA256, OP_HASH160, OP_HASH256,
    OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY have the contract that
    the loop asks for, in every version.
  * `spendRuns`: so have these opcodes, OP_CHECKSIG and OP_CHECKSIGVERIFY
    before tapscript.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

set_option maxRecDepth 65536

/-- The five hash opcodes and the two timelock opcodes. -/
def dataOpcodes : List UInt8 := [0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xb1, 0xb2]

/-- Each of these handlers has the result of the reference in every version
and makes at most three requests for storage. -/
theorem dataRuns {op : UInt8} (listed : op ∈ dataOpcodes) : OpcodeRuns 3 op := by
  simp only [dataOpcodes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact StackRuns.opcode id ripemd160Runs
  · exact StackRuns.opcode id sha1Runs
  · exact StackRuns.opcode id sha256Runs
  · exact StackRuns.opcode id hashRuns
  · exact StackRuns.opcode id hash256Runs
  · exact OpcodeRuns.more (StackRuns.opcode id checkLockTimeRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id checkSequenceRuns) (by decide)

/-- These opcodes and the two checks of one signature. -/
def spendOpcodes : List UInt8 := [0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xac, 0xad, 0xb1, 0xb2]

/-- Each of these handlers has the result of the reference before tapscript
and makes at most 23 requests for storage. -/
theorem spendRuns {op : UInt8} (listed : op ∈ spendOpcodes) : EcdsaRuns 23 op := by
  have split : op ∈ dataOpcodes ∨ op = 0xac ∨ op = 0xad := by
    simp only [spendOpcodes, dataOpcodes, List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
    tauto
  rcases split with data | rfl | rfl
  · exact @OpcodeRuns.ecdsa 23 op (@OpcodeRuns.more 3 23 op (dataRuns data) (by decide))
  · exact @EcdsaStackRuns.opcode 23 0xac id checkSigRuns
  · exact @EcdsaStackRuns.opcode 23 0xad id checkSigVerifyRuns

end BtcLean.Impl.ISA.RV64.CoreEval
