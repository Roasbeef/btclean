import BtcLean.Impl.ISA.LoopShuffle

/-!
  # The equality opcodes in btcd's script loop

  OP_EQUAL replaces the two top items by the answer of a comparison of their
  bytes. OP_EQUALVERIFY removes them and fails if they differ.

  Checked claims:
  * The rules here are those of the interpreter.
  * After OP_EQUALVERIFY the stack holds only items that were on it before.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Script (Context ScriptError)
open BtcLean.Script.Interpreter (encodeBool)

/-- The rule of OP_EQUAL. -/
def equalRule : StackRule := fun _ stack =>
  match stack with
  | x :: y :: rest => .ok (encodeBool (decide (y = x)) :: rest)
  | _ => .error .invalidStackOperation

/-- It is the rule of the interpreter. -/
theorem equal_rule (ctx : Context) : OnStack ctx 135 equalRule := by
  refine ⟨rfl, fun _ _ st => ?_⟩
  obtain ⟨stack, _⟩ := st
  rcases stack with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> rfl

/-- The rule of OP_EQUALVERIFY. -/
def equalVerifyRule : StackRule := fun _ stack =>
  match stack with
  | x :: y :: rest => if y = x then .ok rest else .error .equalVerify
  | _ => .error .invalidStackOperation

/-- It is the rule of the interpreter. -/
theorem equal_verify_rule (ctx : Context) : OnStack ctx 136 equalVerifyRule := by
  refine ⟨rfl, fun _ _ st => ?_⟩
  change Script.Interpreter.equal true st = _
  unfold Script.Interpreter.equal equalVerifyRule
  rcases st.stack with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · rfl
  by_cases same : y = x <;> simp [same] <;> rfl

/-- The items after OP_EQUALVERIFY. -/
def equalVerified : List Item → Option (List Item)
  | x :: y :: rest => if y.bytes = x.bytes then some rest else none
  | _ => none

/-- They are what the rule leaves. -/
theorem equal_verified_rule (data : List UInt8) (items : List Item) :
    (equalVerifyRule data (items.map Item.bytes)).toOption =
      (equalVerified items).map (List.map Item.bytes) := by
  rcases items with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · rfl
  by_cases same : y.bytes = x.bytes <;> simp [equalVerifyRule, equalVerified, same, Except.toOption]

/-- They were on the stack before. -/
theorem equal_verified_mem {items ys : List Item} (h : equalVerified items = some ys) :
    ∀ y ∈ ys, y ∈ items := by
  rcases items with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · cases h
  · cases h
  by_cases same : y.bytes = x.bytes
  · obtain rfl : rest = ys := by simpa [equalVerified, same] using h
    exact fun y mem => .tail _ (.tail _ mem)
  simp [equalVerified, same] at h

end BtcLean.Impl.ISA.Loop
