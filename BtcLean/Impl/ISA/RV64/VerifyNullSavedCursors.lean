import BtcLean.Impl.ISA.RV64.VerifyBackupResultCursors
import BtcLean.Impl.ISA.RV64.VerifyNullSavedRelease

/-!
  # RV64 saved bounds with a null signature

  Checked claims:
  * The P2SH selector determines the caller's original saved bounds.
  * Core either releases the saved key and array or has no saved storage to release.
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

variable {m : Memory} {s t : State} {key : List UInt8} {flags : Flags} {verdict : Word}

/-- The caller sees the exact vector bounds selected by the P2SH flag. -/
theorem SavedNullPair.bounds (copy : SavedNullPair flags m key) :
    readLE m (sp + 80) 8 = savedStart flags ∧
    readLE m (sp + 88) 8 = savedEnd flags ∧
    readLE m (sp + 96) 8 = savedEnd flags := by
  unfold SavedNullPair at copy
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

/-- The trace contains the saved key release and the array release
when the caller made a saved copy. Otherwise it stays at the same PC. -/
def DropSavedNull (flags : Flags) (key : List UInt8) (s t : State) : Prop :=
  if flags.p2sh then SavedNullDeleted key s t else t = s

/-- Entering the active stack destructor preserves the verdict and memory. -/
theorem AtRelease.dropNull (entry : AtRelease flags verdict s)
    (copy : SavedNullPair flags s.mem key)
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem) :
    ∃ t, DropSavedNull flags key s t ∧ MainEntry coreRV64VerifyScriptBase t ∧
      Leaving (registers flags) sp 0x6028 verdict t.regs ∧ t.mem = s.mem := by
  obtain ⟨pc, cur⟩ := entry
  unfold SavedNullPair at copy
  unfold savedStart savedEnd at cur
  unfold DropSavedNull
  split at copy
  · rename_i enabled
    rw [ite_eq_left enabled, ite_eq_left enabled] at cur
    obtain ⟨t, release, target, leave, same⟩ := copy.release env pc cur
    exact ⟨t, by rw [ite_eq_left enabled]; exact release, .inr target, leave, same⟩
  rename_i disabled
  rw [ite_eq_right disabled, ite_eq_right disabled] at cur
  exact ⟨s, by rw [ite_eq_right disabled], .inl ⟨pc, cur.2.1, cur.2.2.1⟩, cur.1, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
