import BtcLean.Impl.ISA.CoreTimelockImages
import BtcLean.Impl.ISA.RV64.CoreCheckerObject

/-!
  # The timelock methods in the checker's method table on RV64

  Checked claims:
  * This module states a contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open CoreSpend

/-- The third and the fourth entry of the method table at `table` name
Core's CheckLockTime and CheckSequence. -/
structure TimelockMethods (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (table : Word) : Prop where
  /-- CheckLockTime. -/
  lockTime : readLE base (table + 16#64) 8 = coreRV64CheckLockTimeBase
  /-- Its entry can be read. -/
  lockTimeRead : DataAccess p.readable (table + 16#64) 8
  /-- CheckSequence. -/
  sequence : readLE base (table + 24#64) 8 = coreRV64CheckSequenceBase
  /-- Its entry can be read. -/
  sequenceRead : DataAccess p.readable (table + 24#64) 8
  /-- Both entries are in use. -/
  own : H.Owned base (table + 16#64) 16
  /-- They are not on the stack. -/
  away : Apart S (table + 16#64, 16)

end BtcLean.Impl.ISA.RV64.CoreEval
