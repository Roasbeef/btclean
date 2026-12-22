import BtcLean.Impl.ISA.Spend.ConstructorFlags

/-!
  # Consensus bits before the first parser call

  NewEngine checks two policy bits before parsing the scripts. Neither
  is present in the consensus argument, regardless of the witness.

  Checked claims:
  * The two machine tests for SIGPUSHONLY are false for every flag set.
-/

namespace BtcLean.Impl.ISA.Spend

/-- Neither btcd caller sets SIGPUSHONLY in its flag argument. -/
theorem btcdFlagArgument_pushOnly (flags : Script.Flags) :
    let w := ((btcdFlagArgument flags).truncate 32).zeroExtend 64
    w &&& 1024 = 0 ∧ w.getLsbD 10 = false := by
  cases flags
  decide +revert +kernel

end BtcLean.Impl.ISA.Spend
