import BtcLean.Impl.ISA.Spend.WitnessFlags

/-!
  # The consensus word at the CHECKSIG legacy branch

  RV64 tests a word mask. The x86-64 instruction tests one bit
  of its four-byte load. Both examine bit 20, which is outside
  the seven consensus switches encoded by the btcd caller.

  Checked claims:
  * Every encoded consensus word clears both linked tests.
-/

namespace BtcLean.Impl.ISA.Spend

/-- The RV64 mask and x86-64 bit test at legacy signature selection
both see a clear bit 20 for every consensus flag combination. -/
theorem btcdFlagArgument_legacy (f : Script.Flags) :
    let bits := btcdFlagArgument f
    bits &&& 1048576 = 0 ∧ ((bits.truncate 32).zeroExtend 64).getLsbD 20 = false := by
  cases f
  decide +revert +kernel

end BtcLean.Impl.ISA.Spend
