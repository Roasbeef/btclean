import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64

/-!
  # Two rejections of ContextualCheckBlock in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

/-- The rejections whose message is a constant text. -/
inductive Fault where
  /-- A transaction is not final. -/
  | nonfinal
  /-- The first script starts with other bytes than the height. -/
  | height

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
