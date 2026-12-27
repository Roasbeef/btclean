import BtcLean.Script.Interpreter.Operations

/-!
  # An operand is a number, or it is too long

  Checked claims:
  * `readNumber_cases`: the reference reads an element as a number, or it
    ends with the error for a bad number.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- An element is a number, or the reference reports it. -/
theorem readNumber_cases (item : List UInt8) :
    (ScriptNum.read false 4 item = none ∧ readNumber item = .error .invalidNumber) ∨
      ∃ v, ScriptNum.read false 4 item = some v ∧ readNumber item = .ok v := by
  unfold readNumber
  cases read : ScriptNum.read false 4 item with
  | none => exact .inl ⟨rfl, rfl⟩
  | some v => exact .inr ⟨v, rfl, rfl⟩

end BtcLean.Impl.ISA.Spend
