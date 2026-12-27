import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary.Movable
import BtcLean.Impl.ISA.X86.Wide.Loaded

/-!
  # What the function that removes a node of a red-black tree needs on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Movable SetHeader Shape)
open Wide

/-- RDI is a node of the tree with the header RSI. The nodes `xs` are before it and the nodes
`ys` behind it. The return address is not in the set. -/
structure Unlinking (p : Permissions) (s : State) (t : Shape) (xs ys : List Word) : Prop where
  /-- The tree. -/
  tree : SetHeader s.mem (s.regs 6) t
  /-- The nodes and the header. -/
  own : Movable (user p) (s.regs 4 - 4096#64, 4104) (s.regs 6 :: t.list)
  /-- The place of the node. -/
  order : t.list = xs ++ s.regs 7 :: ys

end BtcLean.Impl.ISA.X86.Chain
