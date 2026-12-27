import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdGlobals
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.Go.SortLibrary

/-!
  # The code for the relative lock times in btcd on RV64

  Checked claims:
  * `SequenceCode.frozen`: the code stays.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The code of `calcSequenceLock` and of the functions that it calls. -/
structure SequenceCode (p : Permissions) (m : Memory) : Prop extends ConnectCode p m where
  /-- The functions for block headers. -/
  header : Linked p BtcdHeaderRV64.image m

/-- The code stays. -/
theorem SequenceCode.frozen {p : Permissions} {m heap : Memory} (h : SequenceCode p m)
    (frozen : Frozen p m heap) : SequenceCode p heap := by
  obtain ⟨code, header⟩ := h
  have code := code.frozen frozen
  rv_transport frozen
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
  lock : Constant S btcdRV64SequenceLockTypeBase btcdRV64SequenceLockType
  /-- The number that changes a time of the package `time` into seconds since 1970, minus one. -/
  limit : Constant S btcdRV64SequenceLimitBase btcdRV64SequenceLimit
  /-- It can be read. -/
  limitShown : Shown G.p.readable 8 (btcdRV64SequenceLimitBase, 8)

end BtcLean.Impl.ISA.RV64.Chain
