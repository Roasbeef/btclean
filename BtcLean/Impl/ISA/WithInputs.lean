import Init

/-!
  # Optional call arguments in interpreter proofs

  Checked claims:
  * One execution establishes both the original postcondition and
    its extension with saved signature inputs.
-/

namespace BtcLean.Impl.ISA

/-- An existing postcondition can also expose the caller fields needed
by a signature check. The default projections retain the earlier API. -/
abbrev WithInputs (carry : Bool) (post extra : Prop) : Prop :=
  if carry then post ∧ extra else post

/-- The same execution supplies either projection. -/
theorem WithInputs.intro {carry : Bool} {post extra : Prop} (h : post) (args : extra) :
    WithInputs carry post extra := by
  cases carry
  · exact h
  exact ⟨h, args⟩

end BtcLean.Impl.ISA
