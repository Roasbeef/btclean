import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The variables for a block to attach
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The element `y` of the list has the node `v`. The variable at `x` points to the
block. -/
structure AttachCells (sp y v x w : Word) (heap : Memory) : Prop where
  /-- The element. -/
  element : readLE heap (sp + 184#64) 8 = y
  /-- The node. -/
  node : readLE heap (sp + 352#64) 8 = v
  /-- The pointer to the block. -/
  block : readLE heap (sp + 392#64) 8 = x
  /-- The block. -/
  pointer : readLE heap x 8 = w

end BtcLean.Impl.ISA.RV64.Chain
