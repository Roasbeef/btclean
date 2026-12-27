import BtcLean.Impl.ISA.BlockImages.CoreChainAMD64
import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.BlockImages.CoreTreeAMD64
import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.X86.Wide.Loaded

/-!
  # The code of Core's chain selection on x86-64

  Checked claims:
  * `ChainCode.frozen`: the code stays in memory during a run.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.BlockImages
open Wide

/-- The machine code is in memory. -/
structure ChainCode (p : Permissions) (m : Memory) : Prop where
  /-- The candidates and the active chain. -/
  chain : Linked p CoreChainAMD64.image m
  /-- The order of the candidates. -/
  header : Linked p CoreHeaderAMD64.image m
  /-- The numbers with 256 bits. -/
  uint : Linked p CoreUintAMD64.image m
  /-- The set of changed entries, and the step to the next node of a tree. -/
  index : Linked p CoreIndexAMD64.image m
  /-- The step to the node before. -/
  tree : Linked p CoreTreeAMD64.image m

/-- The code stays in memory during a run. -/
theorem ChainCode.frozen {p : Permissions} {m heap : Memory} (h : ChainCode p m)
    (keep : Frozen (user p) m heap) : ChainCode p heap :=
  ⟨h.chain.frozen keep, h.header.frozen keep, h.uint.frozen keep, h.index.frozen keep,
    h.tree.frozen keep⟩

end BtcLean.Impl.ISA.X86.Chain
