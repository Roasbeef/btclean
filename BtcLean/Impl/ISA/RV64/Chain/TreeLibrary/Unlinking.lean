import BtcLean.Impl.ISA.RV64.Chain.Shape
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary.Movable

/-!
  # What `_Rb_tree_rebalance_for_erase` needs on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word State)
open Wide

/-- A0 is a node of the tree with the header A1. The nodes `xs` are before it and the nodes `ys`
behind it. -/
structure Unlinking (p : Permissions) (s : State) (t : Shape) (xs ys : List Word) : Prop where
  /-- The tree. -/
  tree : SetHeader s.mem (s.regs 11) t
  /-- The nodes and the header. -/
  own : Movable p (s.regs 2 - 4096, 4096) (s.regs 11 :: t.list)
  /-- The place of the node. -/
  order : t.list = xs ++ s.regs 10 :: ys

end BtcLean.Impl.ISA.RV64.Chain
