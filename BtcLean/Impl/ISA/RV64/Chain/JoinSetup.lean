import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # What btcd's checkConnectBlock keeps about the first two rules on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function computes before the loops: the slice of transactions and the flags for the
script hashes and the witnesses. -/
structure JoinSetup (u : Nat → Word) (d : Word) (len : Nat) (p2sh segwit : Prop) [Decidable p2sh]
    [Decidable segwit] (m : Memory) : Prop where
  /-- The array of the transactions. -/
  data : readLE m (u 2 + 18446744073709551528#64) 8 = d
  /-- The number of transactions. -/
  size : readLE m (u 2 + 18446744073709551424#64) 8 = BitVec.ofNat 64 len
  /-- The flag for script hashes. -/
  hashes : readLE m (u 2 + 18446744073709551420#64) 1 = if p2sh then 1#64 else 0#64
  /-- The flag for witnesses. -/
  witness : readLE m (u 2 + 18446744073709551418#64) 1 = if segwit then 1#64 else 0#64
  /-- The state of the deployment for witnesses. It is three if the deployment is active. -/
  state : readLE m (u 2 + 18446744073709551504#64) 8 = 3#64 ↔ segwit

end BtcLean.Impl.ISA.RV64.Chain
