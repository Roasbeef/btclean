import BtcLean.Impl.ISA.Spend.SignatureFlags

/-!
  # The btcd LOW_S bit after a successful DER check

  Checked claims:
  * The model's consensus arguments always skip LOW_S on both ISAs,
    independently of DERSIG and witness activation.
-/

namespace BtcLean.Impl.ISA.Spend

/-- Neither linked implementation tests scalar magnitude after the DER
checks when it loads the flags of the selected consensus execution. -/
theorem btcdFlagArgument_lowS (flags : Script.Flags) :
    (btcdFlagArgument flags &&& 128 == 0) = true ∧
      (!(btcdFlagArgument flags).getLsbD 7) = true := by
  cases flags
  decide +revert +kernel

end BtcLean.Impl.ISA.Spend
