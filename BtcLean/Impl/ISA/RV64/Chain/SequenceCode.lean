import BtcLean.Impl.ISA.BlockImages.BtcdHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdGlobals
import BtcLean.Impl.ISA.RV64.Chain.BtcdTables
import BtcLean.Impl.ISA.RV64.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.Go.SortLibrary
import BtcLean.Impl.ISA.RV64.Chain.SequenceInputs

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

end BtcLean.Impl.ISA.RV64.Chain
