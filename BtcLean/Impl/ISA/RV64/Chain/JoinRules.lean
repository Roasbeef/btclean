import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # What btcd's checkConnectBlock keeps about its other rules on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function decides from the height and the version of the block: whether it checks the
scripts, and whether the rules of BIP66 and BIP65 count. -/
structure JoinRules (u : Nat → Word) (run der locks : Prop) [Decidable run] [Decidable der]
    [Decidable locks] (m : Memory) : Prop where
  /-- The flag for the scripts. -/
  run : readLE m (u 2 + 18446744073709551419#64) 1 = if run then 1#64 else 0#64
  /-- The flag for BIP66. -/
  der : readLE m (u 2 + 18446744073709551421#64) 1 = if der then 1#64 else 0#64
  /-- The flag for BIP65. -/
  locks : readLE m (u 2 + 18446744073709551422#64) 1 = if locks then 1#64 else 0#64

end BtcLean.Impl.ISA.RV64.Chain
