import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # The type `Shape`

  This type belongs to `Shape.lean`:
  red-black trees in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A tree of nodes. -/
inductive Shape where
  /-- No node. -/
  | leaf
  /-- The color, the left subtree, the address of the node and the right subtree. -/
  | node (red : Bool) (left : Shape) (at_ : Word) (right : Shape)

end BtcLean.Impl.ISA.RV64.Chain
