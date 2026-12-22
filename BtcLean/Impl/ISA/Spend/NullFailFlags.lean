import BtcLean.Impl.ISA.Spend.ConstructorFlags
import BtcLean.Impl.ISA.RV64.ExecuteSigDecision
import BtcLean.Impl.ISA.X86.ExecuteSigDecision

/-!
  # The two btcd NULLFAIL tests on consensus flags

  The RV64 branch masks the loaded engine word with 512. The x86-64
  branch tests bit nine after a 32-bit load. The selected consensus
  flag argument never includes this policy bit.

  Checked claims:
  * Each target's measured NULLFAIL check is clear for every consensus word.
-/

namespace BtcLean.Impl.ISA.Spend

/-- The RV64 mask at the false-result branch yields zero for every
consensus flag argument supplied to the constructor. -/
theorem btcdFlagArgument_nullFailRV64 (flags : Script.Flags) :
    (btcdFlagArgument flags &&& 512) = 0 := by
  cases flags
  decide +revert +kernel

/-- The x86-64 bit test at the false-result branch is clear after the
32-bit load for every consensus flag argument. -/
theorem btcdFlagArgument_nullFailX86 (flags : Script.Flags) :
    (((btcdFlagArgument flags).truncate 32).zeroExtend 64).getLsbD 9 = false := by
  cases flags
  decide +revert +kernel

end BtcLean.Impl.ISA.Spend
