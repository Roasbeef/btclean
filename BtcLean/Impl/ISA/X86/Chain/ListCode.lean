import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.BlockImages.BtcdSizesAMD64
import BtcLean.Impl.ISA.X86.Chain.ListRegisters
import BtcLean.Impl.ISA.X86.Chain.ListRoom
import BtcLean.Impl.ISA.X86.Chain.ListSlots

/-!
  # The code that btcd's Block.Transactions runs on x86-64

  The method needs its own code and that of the sizes. This module has the ranges that
  the loop writes and the tactic that opens the state of the method.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Wide Go

/-- The functions that the method runs. -/
structure ListCode (G : Program) (heap : Memory) : Prop where
  /-- The method. -/
  merkle : Linked G.p BlockImages.BtcdMerkleAMD64.image heap
  /-- The sizes. -/
  sizes : Linked G.p BlockImages.BtcdSizesAMD64.image heap

/-- The ranges that the loop may write. The rest of the array has `j` pointers and starts
at `e`. -/
abbrev listCells (u : Nat → Word) (a e : Word) (j : Nat) : List (Word × Nat) :=
  [(u 4 + 18446744073709551528#64, 88), (u 4 + 8#64, 8), (a + 72#64, 32), (e, 8 * j)]

/-- Name the facts about the storage of the method. -/
macro (name := listOpenTactic) "list_open " room:ident mid:ident slots:ident code:ident :
    tactic => do
  let id := Lean.mkIdent
  `(tactic|
    (have $(id `frame) := ($room).frame
     have $(id `below) := ($room).below
     have $(id `spill) := ($room).spill
     have $(id `cells) := ($room).cells
     have $(id `top) := ($room).top
     have $(id `link) := ($room).link
     have $(id `thread) := ($room).thread
     have ⟨$(id `low_zero), $(id `high_zero)⟩ := ($room).zero
     have $(id `fa) := ($room).frame_away
     have $(id `la) := ($room).link_away
     have $(id `sa) := ($room).spill_away
     obtain ⟨$(id `merkle), $(id `sizes)⟩ := $code
     obtain ⟨$(id `top_now), $(id `base_now), $(id `thread_now), $(id `low_now),
       $(id `high_now), $(id `forward_now), $(id `back), $(id `saved)⟩ := $mid
     obtain ⟨$(id `self), $(id `num), $(id `list), $(id `ptr), $(id `len), $(id `cap)⟩ := $slots
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident))

end BtcLean.Impl.ISA.X86.Chain
