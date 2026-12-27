import BtcLean.Impl.ISA.Symbolic.Definition

/-!
  # Results of a symbolic computation

  A computation can stop for two reasons. It may need a definition that the
  table does not have. The generator of a table adds it and tries again. Or
  the code may do something that the computation does not support.

  Checked claims:
  * A successful sequence consists of two successful parts.
-/

namespace BtcLean.Impl.ISA.Symbolic

/-- A value or the reason why there is none. -/
inductive Result (α : Type) where
  /-- The computation succeeded. -/
  | ok (value : α)
  /-- The table has no name for this definition. -/
  | miss (missing : Definition)
  /-- The computation does not support this case. The number tells which. -/
  | fail (reason : Nat)
  deriving Repr, Inhabited

namespace Result

variable {α β : Type}

/-- Continue with the value of a successful computation. -/
def bind : Result α → (α → Result β) → Result β
  | ok a, f => f a
  | miss d, _ => miss d
  | fail n, _ => fail n

/-- A successful sequence consists of two successful parts. -/
theorem of_bind {x : Result α} {f : α → Result β} {b : β} (h : x.bind f = ok b) :
    ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | miss d => contradiction
  | fail n => contradiction

end Result

end BtcLean.Impl.ISA.Symbolic
