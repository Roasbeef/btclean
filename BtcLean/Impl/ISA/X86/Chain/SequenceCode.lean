import BtcLean.Impl.ISA.BlockImages.BtcdHeaderAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdGlobals
import BtcLean.Impl.ISA.X86.Chain.BtcdTables
import BtcLean.Impl.ISA.X86.Chain.ConnectCode
import BtcLean.Impl.ISA.X86.Chain.Go.SortLibrary

/-!
  # The code for the relative lock times in btcd on x86-64

  Checked claims:
  * `SequenceCode.frozen`: the code stays.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64.Go (Constant Given)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {m heap : Memory}

/-- The code of `calcSequenceLock` and of the functions that it calls. -/
structure SequenceCode (G : Program) (m : Memory) : Prop extends ConnectCode G m where
  /-- The functions for block headers. -/
  header : Linked G.p BtcdHeaderAMD64.image m

/-- The code stays. -/
theorem SequenceCode.frozen (h : SequenceCode G m) (frozen : Frozen (user G.p) m heap) :
    SequenceCode G heap := by
  obtain ⟨code, header⟩ := h
  have code := code.frozen frozen
  x_transport frozen
  exact ⟨code, header⟩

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
