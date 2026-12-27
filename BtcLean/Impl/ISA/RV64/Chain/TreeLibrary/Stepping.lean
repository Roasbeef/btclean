import BtcLean.Impl.ISA.RV64.Chain.Shape
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary.Movable

/-!
  # The type `Stepping`

  This type belongs to `TreeLibrary.lean`:
  the tree functions of the C++ library on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry heapScratch)
open Wide

/-- What `_Rb_tree_decrement` needs. A0 is a node and `x` the one before it. -/
structure Stepping (p : Permissions) (s : State) (h : Word) (t : Shape) (xs ys : List Word)
    (x : Word) : Prop where
  /-- The tree. -/
  tree : SetHeader s.mem h t
  /-- The nodes and the header. -/
  own : Movable p (s.regs 2 - 4096, 4096) (h :: t.list)
  /-- The place of the node. -/
  order : t.list = xs ++ x :: s.regs 10 :: ys

end BtcLean.Impl.ISA.RV64.Chain
