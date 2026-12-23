import BtcLean.Impl.ISA.RV64.VerifySavedDestroy

/-!
  # Skipping a null final key in the saved RV64 stack

  The first saved payload can be either a real allocation or a null
  vector. Both cases reach the same increment and test of the next slot.

  Checked claims:
  * A null key is read and skipped before deleting the entire array.
  * Two null headers take the same array release without a payload delete.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard verdict array size : Word}

/-- After the first entry the verifier skips the null key and
requests deletion of the full array using the saved capacity. -/
theorem dropSavedLastNull (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict array (array + 24 + 24) size regs)
    (item : regs 8 = array) (nz : array ≠ 0)
    (read : DataAccess p.readable (array + 24) 8) (empty : readLE m (array + 24) 8 = 0)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 402, regs, m⟩ (fun t =>
      DeleteAt base 424 array size m t ∧ Leaving r sp guard verdict t.regs) := by
  obtain ⟨leaving, start, finish, count⟩ := state
  rv_block mapped
  rw [item, finish, ite_eq_left (by simp)]
  rv_block mapped
  rw [empty, ite_eq_left (by simp)]
  exact ⟨read, dropSavedArray mapped ⟨leaving, start, finish, count⟩ rfl nz ex⟩

/-- Neither header has a payload to release. Both null checks
precede the single sized delete of the saved array. -/
theorem dropSavedBothNull (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict array (array + 24 + 24) size regs)
    (nz : array ≠ 0)
    (first : DataAccess p.readable array 8) (empty : readLE m array 8 = 0)
    (second : DataAccess p.readable (array + 24) 8) (last : readLE m (array + 24) 8 = 0)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 380, regs, m⟩ (fun t =>
      DeleteAt base 424 array size m t ∧ Leaving r sp guard verdict t.regs) := by
  obtain ⟨leaving, start, finish, count⟩ := state
  rv_block mapped
  rw [finish, start, ite_eq_right (by simp [BitVec.add_assoc])]
  rv_block mapped
  rw [empty, ite_eq_left (by simp)]
  exact ⟨first, dropSavedLastNull mapped ⟨leaving, start, finish, count⟩ rfl nz second last ex⟩

end BtcLean.Impl.ISA.RV64.Verify
