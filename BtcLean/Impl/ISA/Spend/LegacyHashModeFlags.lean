import BtcLean.Impl.ISA.Spend.KeyHashFlags
import BtcLean.Impl.ISA.Spend.LegacyHashModeBase
import BtcLean.Impl.ISA.Spend.LegacyHashModeSelected
import BtcLean.Impl.ISA.Spend.LegacyHashModeIsolated
import BtcLean.Impl.ISA.Spend.LegacyHashModeHigh

/-!
  # The eight example spends under all consensus flags

  The flag theorem applies to the independent Script checks.
  Showing that an executable received a particular flag word
  still requires a proof about its own caller and branches.

  Checked claims:
  * All eight strict signatures pass for every consensus flag record.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script

set_option maxRecDepth 65536


/-- The signed four-output example has strict DER and no witness.
A passing independent check therefore passes under every flag set. -/
theorem ModeFields.accepts_flags {f : Fixture} {method : UInt8} {bytes : List UInt8}
    (fields : ModeFields f method bytes)
    (ok : scriptCheck .none allCoins 2 (modeTx f) = true) (flags : Flags) :
    scriptCheck flags allCoins 2 (modeTx f) = true := by
  obtain ⟨_, ordered, spent, _, _, strict, _⟩ := fields
  rw [scriptCheck_keyHashFlags_strict flags ordered (modeTx_selected f) spent f.seq f.pk
    f.size strict rfl, ok]

/-- The selected signature passes on all eight signing examples
under any setting of the seven consensus flags. -/
theorem mode_examples_flags (flags : Flags) :
    scriptCheck flags allCoins 2 (modeTx modeFallback) = true ∧
    scriptCheck flags allCoins 2 (modeTx modeStandard) = true ∧
    scriptCheck flags allCoins 2 (modeTx modeOmit) = true ∧
    scriptCheck flags allCoins 2 (modeTx modeSelected) = true ∧
    scriptCheck flags allCoins 2 (modeTx modeOneInput) = true ∧
    scriptCheck flags allCoins 2 (modeTx modeOneInputOmit) = true ∧
    scriptCheck flags allCoins 2 (modeTx modeOneInputSelected) = true ∧
    scriptCheck flags allCoins 2 (modeTx modeHighBits) = true :=
  ⟨modeFallback_accepts.2.1.accepts_flags modeFallback_accepts.2.2 flags,
    modeStandard_accepts.2.1.accepts_flags modeStandard_accepts.2.2 flags,
    modeOmit_accepts.2.1.accepts_flags modeOmit_accepts.2.2 flags,
    modeSelected_accepts.2.1.accepts_flags modeSelected_accepts.2.2 flags,
    modeOneInput_accepts.2.1.accepts_flags modeOneInput_accepts.2.2 flags,
    modeOneInputOmit_accepts.2.1.accepts_flags modeOneInputOmit_accepts.2.2 flags,
    modeOneInputSelected_accepts.2.1.accepts_flags modeOneInputSelected_accepts.2.2 flags,
    modeHighBits_accepts.2.1.accepts_flags modeHighBits_accepts.2.2 flags⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
