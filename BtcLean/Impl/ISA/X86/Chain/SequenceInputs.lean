import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.ConnectCode
import BtcLean.Impl.ISA.X86.Chain.Go.SortLibrary

/-!
  # The constants for the relative lock times in btcd on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64.Go (Constant Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The constants for the relative lock times. -/
structure SequenceInputs (G : Program) (S : Given) : Prop where
  /-- The constants for the coins. -/
  coins : CoinInputs G S
  /-- The method table of a node. -/
  tables : BtcdTables G S
  /-- The global variables. -/
  globals : BtcdGlobals G S
  /-- The type `SequenceLock`. -/
  lock : Constant S btcdAMD64SequenceLockTypeBase btcdAMD64SequenceLockType

end BtcLean.Impl.ISA.X86.Chain
