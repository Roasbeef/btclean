import BtcLean.Impl.ISA.RV64.Chain.Sealed
import BtcLean.Impl.ISA.X86.Wide.Access

/-!
  # Bytes that the program does not write any more on x86-64

  Checked claims:
  * `user_sealed`: sealed bytes and canonical addresses restrict the permissions in
    either order.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {S : List (Word × Nat)}

/-- The two restrictions commute. -/
theorem user_sealed : user (p.sealed S) = (user p).sealed S := by
  have write : writes (p.sealed S) = fun a => writes p a ∧ Outside S a :=
    funext fun _ => propext and_assoc.symm
  simp only [user, Permissions.sealed] at write ⊢
  congr 1

end BtcLean.Impl.ISA.X86.Chain
