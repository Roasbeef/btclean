import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The registers at the head of the loop over the blocks to detach
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- The loop has done `k` blocks. -/
structure DetachHead (J : VerifyPlace) (k : Nat) (q : Nat → Word) : Prop where
  /-- The next element of the list. -/
  next : q 5 = cursor J.ds k
  /-- The room for blocks. -/
  room : q 6 = BitVec.ofNat 64 J.vs.length
  /-- The room for slices of coins. -/
  room' : q 7 = BitVec.ofNat 64 J.vs.length
  /-- The array of blocks. -/
  one : q 8 = J.one
  /-- The array of these slices. -/
  two : q 9 = J.two
  /-- The number of blocks. -/
  size : q 11 = BitVec.ofNat 64 k
  /-- The number of slices. -/
  size' : q 12 = BitVec.ofNat 64 k

end BtcLean.Impl.ISA.RV64.Chain
