import BtcLean.Impl.ISA.CoreTimelockImages
import BtcLean.Impl.ISA.X86.CheckSigCheckerObject

/-!
  # The timelock methods in the checker's method table on x86-64

  Checked claims:
  * This module states a contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

/-- The third and the fourth entry of the method table at `table` name
Core's CheckLockTime and CheckSequence. -/
structure TimelockMethods (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (table : Word) : Prop where
  /-- CheckLockTime. -/
  lockTime : readLE base (table + 16#64) 8 = coreAMD64CheckLockTimeBase
  /-- CheckSequence. -/
  sequence : readLE base (table + 24#64) 8 = coreAMD64CheckSequenceBase
  /-- Both entries can be read. -/
  read : UserSpan p.readable (table + 16#64) 16
  /-- They are in use. -/
  own : H.Owned base (table + 16#64) 16
  /-- They are not on the stack. -/
  away : Apart S (table + 16#64, 16)

end BtcLean.Impl.ISA.X86.Interpreter
