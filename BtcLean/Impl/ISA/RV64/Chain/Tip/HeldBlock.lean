import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # A block that a function of the node has in hand
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- A function has a block, and it counts as a user of this block. -/
structure HeldBlock where
  /-- The block index entry of the block. -/
  entry : Word
  /-- The address of the block. -/
  block : Word
  /-- The record that counts the references to the block. -/
  control : Word
  /-- The number of references of the function. -/
  refs : Nat

/-- The function has given a reference back. Without a reference it has no block. -/
def HeldBlock.drop (h : HeldBlock) : Option HeldBlock :=
  if h.refs ≤ 1 then none else some { h with refs := h.refs - 1 }

end BtcLean.Impl.ISA.RV64.Chain
