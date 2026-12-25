import BtcLean.Impl.ISA.RV64.CoreEvalBinary
import BtcLean.Impl.ISA.RV64.CoreEvalNumberRun
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode
import BtcLean.Impl.ISA.RV64.CoreEvalWithin

/-!
  # The opcodes that compute with numbers on RV64

  Checked claims:
  * `arithmeticRuns`: OP_1NEGATE, OP_1 to OP_16, OP_DEPTH, OP_SIZE and all
    enabled arithmetic opcodes have the contract that the loop asks for, with
    every signature version.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.ISA.Spend (Signing Special)

set_option maxRecDepth 65536

/-- OP_1NEGATE and OP_1 to OP_16. -/
def smallOpcodes : List UInt8 :=
  [0x4f, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59, 0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f,
    0x60]

/-- The opcodes that push a small number, OP_DEPTH and OP_SIZE, the unary and
the binary arithmetic opcodes, and OP_WITHIN. -/
def arithmeticOpcodes : List UInt8 :=
  smallOpcodes ++ [0x74, 0x82] ++ unaryBytes ++ binaryBytes ++ [0xa5]

/-- None of them moves elements between the stacks, changes a conditional or
checks a signature. -/
private theorem arithmeticPlain : ∀ op ∈ arithmeticOpcodes,
    ¬Special (Script.Opcode.ofByte op) ∧ ¬Signing (Script.Opcode.ofByte op) := by
  simp only [arithmeticOpcodes, smallOpcodes, unaryBytes, binaryBytes, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨id, id⟩

/-- The first group pushes a constant. -/
private theorem smallRange : ∀ op ∈ smallOpcodes,
    0x4f ≤ op.toNat ∧ op.toNat ≤ 0x60 ∧ op.toNat ≠ 0x50 := by decide

/-- A larger bound on the storage requests is also a bound. -/
private theorem stackMore {op : UInt8} {cost cost' : Nat} (runs : StackRuns cost op)
    (le : cost ≤ cost') : StackRuns cost' op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have stage := at_.stage
  rw [show k + cost' = k + cost + (cost' - cost) by omega] at stage
  exact runs around { at_ with stage := stage.fewer } numbers done

/-- Each of these handlers has the result of the reference on the main stack. -/
private theorem arithmeticStack {op : UInt8} (listed : op ∈ arithmeticOpcodes) :
    StackRuns 5 op := by
  simp only [arithmeticOpcodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    at listed
  rcases listed with (((small | rfl | rfl) | unary) | binary) | rfl
  · obtain ⟨low, high, ne⟩ := smallRange op small
    exact smallRuns low high ne
  · exact depthRuns
  · exact sizeRuns
  · exact unaryRuns unary
  · rcases eq_or_ne op 0x9d with rfl | other
    · exact numEqualVerifyRuns
    · exact binaryRuns binary other
  · exact stackMore withinRuns (by decide)

/-- Each of these handlers has the result of the reference and makes at most
five requests for storage. -/
theorem arithmeticRuns {op : UInt8} (listed : op ∈ arithmeticOpcodes) : OpcodeRuns 5 op :=
  StackRuns.opcode (arithmeticPlain op listed).1 (arithmeticStack listed)
    (arithmeticPlain op listed).2

end BtcLean.Impl.ISA.RV64.CoreEval
