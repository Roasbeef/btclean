import BtcLean.Impl.ISA.Spend.CheckSigFlags

/-!
  # The consensus word at the hash-type check

  The parser saves the last byte before checking the signature's
  encoding. The linked hash-type test uses bit 11. Consensus DERSIG
  occupies bit 6 and takes effect in the next method.

  Checked claims:
  * Every consensus word clears bit 11 in both decoded forms.
-/

namespace BtcLean.Impl.ISA.Spend

/-- The RV64 mask and x86-64 bit test immediately after the hash-type
read both see bit 11 clear for every consensus flag combination. -/
theorem btcdFlagArgument_hashType (f : Script.Flags) :
    let bits := btcdFlagArgument f
    bits &&& 2048 = 0 ∧ ((bits.truncate 32).zeroExtend 64).getLsbD 11 = false := by
  cases f
  decide +revert +kernel

end BtcLean.Impl.ISA.Spend
