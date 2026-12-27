import BtcLean.Impl.ISA.BlockImages.CoreChainRV64
import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.BlockImages.CoreTreeRV64
import BtcLean.Impl.ISA.BlockImages.CoreUintRV64
import BtcLean.Impl.ISA.RV64.WideLoaded

/-!
  # The code of Core's chain selection on RV64

  Checked claims:
  * `ChainCode.frozen`: the code stays in memory during a run.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide

/-- The machine code is in memory. -/
structure ChainCode (p : Permissions) (m : Memory) : Prop where
  /-- The candidates and the active chain. -/
  chain : Linked p CoreChainRV64.image m
  /-- The order of the candidates. -/
  header : Linked p CoreHeaderRV64.image m
  /-- The numbers with 256 bits. -/
  uint : Linked p CoreUintRV64.image m
  /-- The set of changed entries, and the step to the next node of a tree. -/
  index : Linked p CoreIndexRV64.image m
  /-- The step to the node before. -/
  tree : Linked p CoreTreeRV64.image m

/-- The code stays in memory during a run. -/
theorem ChainCode.frozen {p : Permissions} {m heap : Memory} (h : ChainCode p m)
    (keep : Frozen p m heap) : ChainCode p heap :=
  ⟨h.chain.frozen keep, h.header.frozen keep, h.uint.frozen keep, h.index.frozen keep,
    h.tree.frozen keep⟩

end BtcLean.Impl.ISA.RV64.Chain
