import BtcLean.Impl.ISA.LoopShuffle

/-!
  # OP_VERIFY as a rule on the main stack

  Checked claims:
  * The rule removes a true item and refuses a false item and an empty stack.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Script (Context castToBool)
open BtcLean.Script.Interpreter (verifyTop)

/-- The rule of OP_VERIFY. -/
def verifyRule : StackRule := fun _ stack =>
  match stack with
  | [] => .error .invalidStackOperation
  | x :: rest => if castToBool x then .ok rest else .error .verify

/-- It is the rule of the interpreter. -/
theorem verify_rule (ctx : Context) : OnStack ctx 105 verifyRule := by
  refine ⟨rfl, fun _ _ st => ?_⟩
  change verifyTop .verify st = _
  unfold verifyTop verifyRule
  cases st.stack with
  | nil => rfl
  | cons x rest => by_cases value : castToBool x <;> simp [value] <;> rfl

/-- The items after OP_VERIFY. -/
def verified : List Item → Option (List Item)
  | [] => none
  | x :: rest => if castToBool x.bytes then some rest else none

/-- They are what the rule leaves. -/
theorem verified_rule (data : List UInt8) (items : List Item) :
    (verifyRule data (items.map Item.bytes)).toOption =
      (verified items).map (List.map Item.bytes) := by
  cases items with
  | nil => rfl
  | cons x rest =>
    by_cases value : castToBool x.bytes <;> simp [verifyRule, verified, value, Except.toOption]

/-- They were on the stack before. -/
theorem verified_mem {items ys : List Item} (h : verified items = some ys) :
    ∀ y ∈ ys, y ∈ items := by
  cases items with
  | nil => cases h
  | cons x rest =>
    by_cases value : castToBool x.bytes
    · obtain rfl : rest = ys := by simpa [verified, value] using h
      exact fun y mem => .tail _ mem
    simp [verified, value] at h

end BtcLean.Impl.ISA.Loop
