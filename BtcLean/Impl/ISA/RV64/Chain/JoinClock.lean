import BtcLean.Impl.ISA.RV64.Chain.Go.ClockAt

/-!
  # What btcd's checkConnectBlock keeps for the relative lock times on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Go

/-- What the function keeps for the relative lock times: the median time of the blocks before, the
number of transactions and the state of the deployment. -/
structure JoinClock (u : Nat → Word) (len clock : Nat) (m : Memory) : Prop where
  /-- The time has no nanoseconds. -/
  wall : readLE m (u 2 + 18446744073709551480#64) 8 = 0#64
  /-- The seconds. -/
  time : readLE m (u 2 + 18446744073709551472#64) 8 = BitVec.ofNat 64 (clock + epoch)
  /-- The number of transactions. -/
  size : readLE m (u 2 + 18446744073709551496#64) 8 = BitVec.ofNat 64 len
  /-- The deployment is active. -/
  state : readLE m (u 2 + 18446744073709551488#64) 8 = 3#64

end BtcLean.Impl.ISA.RV64.Chain
