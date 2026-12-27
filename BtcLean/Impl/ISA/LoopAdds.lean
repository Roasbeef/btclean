import BtcLean.Impl.ISA.LoopPlace
import BtcLean.Script.Interpreter.ExecState

/-!
  # The rows that one opcode of btcd needs

  The Script rule counts the items after every opcode. The first opcode of a
  witness script can therefore start with more than 1,000 items. This module
  states how many free rows an opcode needs on the main stack. It does not
  depend on the architecture.

  Checked claims:
  * No opcode needs more than three free rows.
  * Two stacks within the limit of the rule leave enough rows for every opcode.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script (ExecState)

/-- The rows above the present ones that an opcode may write. An opcode that
first removes an item and then adds one needs no new row. -/
def adds (op : UInt8) : Nat :=
  if op.toNat ≤ 96 ∧ op ≠ 0x50 then 1
  else if op = 0x6f then 3
  else if op = 0x6e ∨ op = 0x70 then 2
  else if op = 0x73 ∨ op = 0x74 ∨ op = 0x76 ∨ op = 0x78 ∨ op = 0x7d ∨ op = 0x82 then 1
  else 0

/-- The arrays of the two stacks have room for the opcode. Only OP_TOALTSTACK
adds an item to the altstack. -/
def Roomy (pl : Place) (st : ExecState) (op : UInt8) : Prop :=
  st.stack.length + st.altStack.length + adds op ≤ pl.rows ∧
    (st.stack = [] ∨ st.altStack.length < 1000)

/-- A push of data, of -1 or of a number up to 16 needs one row. -/
theorem adds_push {op : UInt8} (low : op.toNat ≤ 96) (used : op ≠ 0x50) : adds op = 1 :=
  ite_eq_left ⟨low, used⟩

/-- A data push needs one row. -/
theorem adds_data {op : UInt8} (small : op.toNat ≤ 78) : adds op = 1 :=
  adds_push (by omega) (by rintro rfl; revert small; decide)

/-- An opcode needs at most three rows. -/
theorem adds_le (op : UInt8) : adds op ≤ 3 := by
  unfold adds
  split
  · omega
  split
  · omega
  split
  · omega
  split <;> omega

/-- Within the limit of the rule there is room for every opcode. -/
theorem Roomy.of_small {pl : Place} {st : ExecState} (op : UInt8) (wide : 1003 ≤ pl.rows)
    (small : st.stack.length + st.altStack.length ≤ 1000) : Roomy pl st op := by
  have := adds_le op
  refine ⟨by omega, ?_⟩
  cases eq : st.stack with
  | nil => exact .inl rfl
  | cons x rest =>
    rw [eq, List.length_cons] at small
    exact .inr (by omega)

end BtcLean.Impl.ISA.Loop
