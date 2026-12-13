import BtcLean.Impl.ISA.RV64.Access

/-!
  # Sharing functional and permission-checked proofs

  A proof with no permission map gives the original functional result.
  A concrete map additionally requires the access checks generated
  from the same decoded operands.

  Checked claims:
  * With a concrete map every requested permission must hold.
-/

namespace BtcLean.Impl.ISA

open RV64 (Permissions)

/-- A condition on the permission map, vacuous for the original model. -/
def Need (mode : Option Permissions) (condition : Permissions → Prop) : Prop :=
  ∀ p, mode = some p → condition p

/-- A register-only operand requires no permissions. -/
theorem Need.trivial (mode : Option Permissions) : Need mode (fun _ => True) ↔ True :=
  ⟨fun _ => .intro, fun _ _ _ => .intro⟩

/-- Both operand checks use the same permission map. -/
theorem Need.and (mode : Option Permissions) (a b : Permissions → Prop) :
    Need mode (fun p => a p ∧ b p) ↔ Need mode a ∧ Need mode b :=
  ⟨fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩,
    fun h p hp => ⟨h.1 p hp, h.2 p hp⟩⟩

/-- A concrete map requires the actual permission check. -/
theorem Need.some {p : Permissions} {condition : Permissions → Prop} :
    Need (Option.some p) condition ↔ condition p := by
  exact ⟨fun h => h p rfl, fun h q eq => Option.some.inj eq ▸ h⟩

end BtcLean.Impl.ISA
