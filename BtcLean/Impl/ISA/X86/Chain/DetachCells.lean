import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The local variables for one block to detach on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The element is at `y`, and the node at `v`. The closures share the pointer at `x` and the
error at `z`. The block is at `w`. -/
structure DetachCells (sp y v x z w : Word) (heap : Memory) : Prop where
  /-- The element of the list. -/
  element : readLE heap (sp + 184#64) 8 = y
  /-- The node. -/
  node : readLE heap (sp + 344#64) 8 = v
  /-- The pointer to the block. -/
  block : readLE heap (sp + 392#64) 8 = x
  /-- The error. -/
  error : readLE heap (sp + 376#64) 8 = z
  /-- The block. -/
  pointer : readLE heap x 8 = w

end BtcLean.Impl.ISA.X86.Chain
