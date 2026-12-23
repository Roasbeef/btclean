import BtcLean.Impl.ISA.Spend.MalformedFlags

/-!
  # The script-hash flag at the constructor call

  Both machines test the low bit of the same Go flags word. Only when
  that bit is set does the 23-byte script-hash template change how
  NewEngine checks scriptSig.

  Checked claims:
  * Both machine tests for BIP16 agree with the consensus flag.
-/

namespace BtcLean.Impl.ISA.Spend

/-- The RV64 mask test and the x86 bit test are both set exactly when
the requested consensus flags enable P2SH. -/
theorem btcdFlagArgument_p2sh (flags : Script.Flags) :
    let w := ((btcdFlagArgument flags).truncate 32).zeroExtend 64
    (w &&& 1 ≠ 0 ↔ flags.p2sh = true) ∧ w.getLsbD 0 = flags.p2sh := by
  cases flags
  decide +revert +kernel

end BtcLean.Impl.ISA.Spend
