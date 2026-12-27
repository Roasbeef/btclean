import BtcLean.Impl.ISA.RV64.Chain.SetFrame

/-!
  # The type `Split`

  This type belongs to `SetDescend.lean`:
  the walk to the place of a new outpoint in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The nodes `xs` are not larger than the outpoint `k` and the nodes `ys` are larger.
The nodes `zs` between them are open. -/
structure Split (t : Shape) (key : Word → OutPoint) (k : OutPoint) (xs zs ys : List Word) :
    Prop where
  /-- All nodes. -/
  order : t.list = xs ++ (zs ++ ys)
  /-- The nodes before the place. -/
  low : ∀ x ∈ xs, ¬keyOf k < keyOf (key x)
  /-- The nodes behind the place. -/
  high : ∀ y ∈ ys, keyOf k < keyOf (key y)

end BtcLean.Impl.ISA.RV64.Chain
