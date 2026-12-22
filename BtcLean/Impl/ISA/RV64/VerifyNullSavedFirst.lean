import BtcLean.Impl.ISA.RV64.VerifySavedDestroy

/-!
  # Skipping the first saved RV64 vector

  The saved stack starts with the OP_0 signature. Its first header
  has a null pointer. Core advances directly to the second header.

  Checked claims:
  * The first release is for the second slot, with that slot's full capacity.
  * Both reads are checked and the saved bounds survive to the call.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard verdict array ptr last size cap : Word}

/-- A null first pointer skips the release for that slot. The next
iteration reads the second header and releases its non-null payload. -/
theorem dropSavedAfterNull (mapped : Text.Mapped base part m)
    (state : Cursors r sp guard verdict array last size regs)
    (more : array ≠ last) (second : array + 24 ≠ last)
    (read : DataAccess p.readable array 8) (empty : readLE m array 8 = 0)
    (next : Span p.readable (array + 24) 24) (aligned : (array + 24).toNat % 8 = 0)
    (value : readLE m (array + 24) 8 = ptr)
    (limit : readLE m (array + 24 + 16) 8 = ptr + cap) (nz : ptr ≠ 0)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 380, regs, m⟩ (fun t =>
      DeleteAt base 402 ptr cap m t ∧ Cursors r sp guard verdict array last size t.regs ∧
      t.regs 8 = array + 24) := by
  obtain ⟨leaving, start, finish, count⟩ := state
  rv_block mapped
  rw [finish, start, ite_eq_right (by simpa using Ne.symm more)]
  rv_block mapped
  rw [empty, ite_eq_left (by simp)]
  exact ⟨read, dropSavedNext mapped ⟨leaving, start, finish, count⟩ rfl second next aligned
    value limit nz ex⟩

end BtcLean.Impl.ISA.RV64.Verify
