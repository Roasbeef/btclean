import BtcLean.Impl.ISA.RV64.VerifyBackupResultCursors
import BtcLean.Impl.ISA.RV64.VerifyZeroKeySavedRelease

/-!
  # RV64 saved bounds with a null key

  Checked claims:
  * The P2SH selector determines the caller's original saved bounds.
  * Only the P2SH branch frees the saved array and any saved signature.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {m : Memory} {s t : State} {bytes : List UInt8} {flags : Flags} {verdict : Word}

/-- The caller sees the exact vector bounds selected by the P2SH flag. -/
theorem SavedZeroKey.bounds (copy : SavedZeroKey flags m bytes) :
    readLE m (sp + 80) 8 = savedStart flags ∧
    readLE m (sp + 88) 8 = savedEnd flags ∧
    readLE m (sp + 96) 8 = savedEnd flags := by
  unfold SavedZeroKey at copy
  unfold savedStart savedEnd
  split at copy
  · rename_i enabled
    simp only [enabled, ite_true]
    obtain ⟨first, last, cap⟩ := copy.header
    rw [BitVec.add_assoc] at last cap
    exact ⟨first, last, cap⟩
  rename_i disabled
  rw [ite_eq_right disabled, ite_eq_right disabled]
  exact copy

/-- The verifier releases the saved array and any nonempty signature
when a saved copy exists. Otherwise it stays at the same PC. -/
def DropSavedZeroKey (flags : Flags) (bytes : List UInt8) (s t : State) : Prop :=
  if flags.p2sh then SavedZeroKeyDeleted bytes s t else t = s

/-- Entering the active stack destructor preserves the verdict and memory. -/
theorem AtRelease.dropZeroKey (entry : AtRelease flags verdict s)
    (copy : SavedZeroKey flags s.mem bytes)
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem) :
    ∃ t, DropSavedZeroKey flags bytes s t ∧ MainEntry coreRV64VerifyScriptBase t ∧
      Leaving (registers flags) sp 0x6028 verdict t.regs ∧ t.mem = s.mem := by
  obtain ⟨pc, cur⟩ := entry
  unfold SavedZeroKey at copy
  unfold savedStart savedEnd at cur
  unfold DropSavedZeroKey
  split at copy
  · rename_i enabled
    rw [ite_eq_left enabled, ite_eq_left enabled] at cur
    obtain ⟨t, release, target, leave, same⟩ := copy.release env pc cur
    exact ⟨t, by rw [ite_eq_left enabled]; exact release, .inr target, leave, same⟩
  rename_i disabled
  rw [ite_eq_right disabled, ite_eq_right disabled] at cur
  exact ⟨s, by rw [ite_eq_right disabled], .inl ⟨pc, cur.2.1, cur.2.2.1⟩, cur.1, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
