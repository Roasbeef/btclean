import BtcLean.Impl.ISA.BlockImages.BtcdProcessRV64
import BtcLean.Impl.ISA.RV64.Chain.BestCode
import BtcLean.Impl.ISA.RV64.Chain.BlockContextCode
import BtcLean.Impl.ISA.RV64.Chain.Go.OrphanView
import BtcLean.Impl.ISA.RV64.Chain.ProcessExit
import BtcLean.Impl.ISA.RV64.Chain.ProcessParts
import BtcLean.Impl.ISA.RV64.Chain.SanityCode

/-!
  # The code for btcd's ProcessBlock

  Checked claims:
  * `ProcessCode.frozen`: steps that leave the code alone keep it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The function and the functions that it calls are in memory. -/
structure ProcessCode (G : Program) (C : CoinView) (O : OrphanView) (m : Memory) : Prop where
  /-- The functions for the best chain. -/
  best : BestCode G C m
  /-- The functions of checkBlockContext. -/
  context : BlockContextCode G m
  /-- The functions of checkBlockSanity. -/
  sanity : SanityCode G m
  /-- The functions maybeAcceptBlock, ProcessBlock, blockExists and processOrphans. -/
  block : Linked G.p BtcdBlockRV64.image m
  /-- The hash of a block. -/
  hash : Linked G.p BtcdProcessRV64.image m
  /-- The functions for the orphans. -/
  orphans : Linked G.p O.code m

variable {G : Program} {C : CoinView} {O : OrphanView} {m heap : Memory}

/-- Steps that leave the code alone keep it. -/
theorem ProcessCode.frozen (h : ProcessCode G C O m) (same : Frozen G.p m heap) :
    ProcessCode G C O heap where
  best := h.best.frozen same
  context := ⟨h.context.jumps.frozen same, h.context.work.frozen same,
    h.context.header.frozen same, h.context.context.frozen same, h.context.points.frozen same,
    h.context.time.frozen same, h.context.block.frozen same, h.context.witness.frozen same,
    h.context.merkle.frozen same, h.context.sizes.frozen same⟩
  sanity := ⟨h.sanity.jumps.frozen same, h.sanity.sanity.frozen same, h.sanity.sizes.frozen same,
    h.sanity.merkle.frozen same, h.sanity.sigOps.frozen same, h.sanity.header.frozen same,
    h.sanity.work.frozen same, h.sanity.time.frozen same⟩
  block := h.block.frozen same
  hash := h.hash.frozen same
  orphans := h.orphans.frozen same

end BtcLean.Impl.ISA.RV64.Chain
