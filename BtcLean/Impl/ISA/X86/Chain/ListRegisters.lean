import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The registers in the loop of btcd's Block.Transactions on x86-64

  The loop keeps the block, the index, the number of transactions and the array in
  registers.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Wide Go

/-- The registers at the head of the loop for the transaction with the index `i`. -/
structure ListRegisters (a d : Word) (n i : Nat) (q : Nat → Word) : Prop where
  /-- The block. -/
  self : q 0 = a
  /-- The index. -/
  index : q 1 = BitVec.ofNat 64 i
  /-- The number of transactions. -/
  num : q 6 = BitVec.ofNat 64 n
  /-- The array. -/
  list : q 7 = d

end BtcLean.Impl.ISA.X86.Chain
