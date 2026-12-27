import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # What btcd's Block.Transactions stores on x86-64

  In the loop, the frame and the block hold the new slice of the transactions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Wide Go

/-- What the frame and the block hold in the loop. The array of the `n` new pointers is
at `d`. -/
structure ListSlots (u : Nat → Word) (a d : Word) (n : Nat) (heap : Memory) : Prop where
  /-- The argument. -/
  self : readLE heap (u 4 + 8#64) 8 = a
  /-- The number of transactions. -/
  num : readLE heap (u 4 + 18446744073709551576#64) 8 = BitVec.ofNat 64 n
  /-- The array. -/
  list : readLE heap (u 4 + 18446744073709551600#64) 8 = d
  /-- The pointer of the slice. -/
  ptr : readLE heap (a + 72#64) 8 = d
  /-- Its length. -/
  len : readLE heap (a + 80#64) 8 = BitVec.ofNat 64 n
  /-- Its capacity. -/
  cap : readLE heap (a + 88#64) 8 = BitVec.ofNat 64 n

end BtcLean.Impl.ISA.X86.Chain
