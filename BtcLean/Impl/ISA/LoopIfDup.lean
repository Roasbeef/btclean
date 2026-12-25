import BtcLean.Impl.ISA.LoopShuffle

/-!
  # OP_IFDUP on the main stack

  Checked claims:
  * The rule here is the rule of the interpreter.
  * A function that leaves the items `ifDuped` leaves the result of the rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Script (Context castToBool)
open BtcLean.Script.Interpreter (applyShuffle)

/-- The rule of OP_IFDUP. -/
def ifDupRule : StackRule := fun _ stack =>
  match stack with
  | [] => .error .invalidStackOperation
  | x :: rest => .ok (if castToBool x then x :: x :: rest else x :: rest)

/-- It is the rule of the interpreter. -/
theorem if_dup_rule (ctx : Context) : OnStack ctx 115 ifDupRule := by
  refine ⟨rfl, fun _ _ st => ?_⟩
  change applyShuffle .ifDup st = _
  obtain ⟨stack, _⟩ := st
  cases stack <;> rfl

/-- The items after OP_IFDUP. -/
def ifDuped : List Item → Option (List Item)
  | [] => none
  | x :: rest => some (if castToBool x.bytes then x :: x :: rest else x :: rest)

/-- They are what the rule leaves. -/
theorem if_duped_rule (data : List UInt8) (items : List Item) :
    (ifDupRule data (items.map Item.bytes)).toOption =
      (ifDuped items).map (List.map Item.bytes) := by
  cases items with
  | nil => rfl
  | cons x rest =>
    by_cases value : castToBool x.bytes <;> simp [ifDupRule, ifDuped, value, Except.toOption]

/-- They were on the stack before. -/
theorem if_duped_mem {items ys : List Item} (h : ifDuped items = some ys) :
    ∀ y ∈ ys, y ∈ items := by
  cases items with
  | nil => cases h
  | cons x rest =>
    obtain rfl := Option.some.inj h
    intro y mem
    split at mem
    · exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ .head _) id
    exact mem

end BtcLean.Impl.ISA.Loop
