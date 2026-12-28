import BtcLean.Impl.ISA.BlockImages.BtcdFlagsAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdIndexAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdViewAMD64
import BtcLean.Impl.ISA.X86.Chain.SequenceCode

/-!
  # The code of btcd's checkConnectBlock on x86-64

  Checked claims:
  * `CheckConnectCode.frozen`: the code stays.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {m heap : Memory}

/-- The code of `checkConnectBlock` and of the functions that it calls. The scripts are not part
of it. -/
structure CheckConnectCode (G : Program) (m : Memory) : Prop extends SequenceCode G m where
  /-- The functions for the script flags and the checkpoints. -/
  flags : Linked G.p BtcdFlagsAMD64.image m
  /-- The functions that read the block index. -/
  indexes : Linked G.p BtcdIndexAMD64.image m
  /-- The functions that read the best chain. -/
  views : Linked G.p BtcdViewAMD64.image m

/-- The code stays. -/
theorem CheckConnectCode.frozen (h : CheckConnectCode G m) (frozen : Frozen (user G.p) m heap) :
    CheckConnectCode G heap := by
  obtain ⟨sequence, flags, indexes, views⟩ := h
  have sequence := sequence.frozen frozen
  x_transport frozen
  exact ⟨sequence, flags, indexes, views⟩

end BtcLean.Impl.ISA.X86.Chain
