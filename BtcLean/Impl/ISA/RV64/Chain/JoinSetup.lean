import BtcLean.Impl.ISA.RV64.Chain.Go.Program
import BtcLean.Impl.ISA.Spend.ConsensusFlags

/-!
  # The locals of btcd's checkConnectBlock on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function computes before the loops: the slice of transactions and the flags for the
scripts. -/
structure JoinSetup (u : Nat → Word) (d : Word) (len : Nat) (flags : Script.Flags) (m : Memory) :
    Prop where
  /-- The array of the transactions. -/
  data : readLE m (u 2 + 18446744073709551528#64) 8 = d
  /-- The number of transactions. -/
  size : readLE m (u 2 + 18446744073709551440#64) 8 = BitVec.ofNat 64 len
  /-- The flags for the scripts. -/
  word : readLE m (u 2 + 18446744073709551436#64) 4 = (Spend.btcdFlagWord flags).zeroExtend 64
  /-- The flag for script hashes. -/
  hashes : readLE m (u 2 + 18446744073709551434#64) 1 = if flags.p2sh then 1#64 else 0#64
  /-- The flag for witnesses. -/
  witness : readLE m (u 2 + 18446744073709551433#64) 1 = if flags.witness then 1#64 else 0#64

end BtcLean.Impl.ISA.RV64.Chain
