import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The duties of a caller of `_Rb_tree_decrement` on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Shape SetHeader Movable)
open Wide

/-- What `_Rb_tree_decrement` needs. RDI is a node and `x` the one before it. -/
structure Stepping (p : Permissions) (s : State) (h : Word) (t : Shape) (xs ys : List Word)
    (x : Word) : Prop where
  /-- The tree. -/
  tree : SetHeader s.mem h t
  /-- The nodes and the header. The return address is not there. -/
  own : Movable (user p) (s.regs 4 - 4096#64, 4104) (h :: t.list)
  /-- The place of the node. -/
  order : t.list = xs ++ x :: s.regs 7 :: ys

end BtcLean.Impl.ISA.X86.Chain
