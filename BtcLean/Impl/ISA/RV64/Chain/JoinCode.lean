import BtcLean.Impl.ISA.BlockImages.BtcdFlagsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexRV64
import BtcLean.Impl.ISA.BlockImages.BtcdViewRV64
import BtcLean.Impl.ISA.RV64.Chain.SequenceCode

/-!
  # The code of btcd's checkConnectBlock on RV64

  Checked claims:
  * `JoinCode.frozen`: the code stays.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions that `checkConnectBlock` calls are in the memory. The calls over the sequence
locks share their code, and the functions for the rules of the scripts come on top. -/
structure JoinCode (p : Permissions) (m : Memory) : Prop extends SequenceCode p m where
  /-- The functions for the script flags and the checkpoints. -/
  flags : Linked p BtcdFlagsRV64.image m
  /-- The functions for the block index. -/
  indexes : Linked p BtcdIndexRV64.image m
  /-- The functions for the best chain. -/
  views : Linked p BtcdViewRV64.image m

/-- The code stays. -/
theorem JoinCode.frozen {p : Permissions} {m heap : Memory} (h : JoinCode p m)
    (frozen : Frozen p m heap) : JoinCode p heap := by
  obtain ⟨code, flags, indexes, views⟩ := h
  have code := code.frozen frozen
  rv_transport frozen
  exact ⟨code, flags, indexes, views⟩

end BtcLean.Impl.ISA.RV64.Chain
