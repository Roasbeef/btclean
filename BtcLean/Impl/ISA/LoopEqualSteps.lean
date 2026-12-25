import BtcLean.Impl.ISA.LoopEqual
import BtcLean.Impl.ISA.LoopVerifyRule

/-!
  # The rule of OP_EQUALVERIFY in two steps

  btcd runs OP_EQUALVERIFY as OP_EQUAL followed by OP_VERIFY with an error code
  of its own. The Script rule tests the answer directly and pushes nothing.

  Checked claims:
  * The rule of OP_EQUALVERIFY is the rule of OP_EQUAL followed by the rule of
    OP_VERIFY.
  * OP_EQUAL does not make the main stack longer.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script (ExecState)
open BtcLean.Script.Interpreter (equal verifyTop)

variable {st mid : ExecState}

/-- OP_EQUAL changes only the main stack. -/
theorem equal_stack (data : List UInt8) (st : ExecState) :
    (equalRule data st.stack).map (fun s => { st with stack := s }) = equal false st := by
  obtain ⟨stack, _⟩ := st
  rcases stack with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> rfl

/-- OP_EQUALVERIFY is OP_EQUAL and then OP_VERIFY. -/
theorem equal_verify (st : ExecState) :
    equal true st = (equal false st).bind (verifyTop .equalVerify) := by
  obtain ⟨stack, _⟩ := st
  rcases stack with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · rfl
  by_cases same : y = x <;>
    simp [equal, Except.bind, verifyTop, castToBool_encodeBool, same]

/-- OP_EQUAL replaces two items by one. -/
theorem equal_shorter (h : equal false st = .ok mid) : mid.stack.length ≤ st.stack.length := by
  obtain ⟨stack, _⟩ := st
  rcases stack with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · cases h
  · cases h
  cases h
  simp

end BtcLean.Impl.ISA.Loop
