import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.X86.Chain.VerifyPlace

/-!
  # The registers at the head of the loop over the blocks to detach on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (cursor)

/-- The loop has done `k` blocks. -/
structure DetachHead (J : VerifyPlace) (k : Nat) (q : Nat → Word) : Prop where
  /-- The next element of the list. -/
  next : q 2 = cursor J.ds k
  /-- The room for blocks. -/
  room : q 1 = BitVec.ofNat 64 J.vs.length
  /-- The room for slices of coins. -/
  room' : q 3 = BitVec.ofNat 64 J.vs.length
  /-- The array of blocks. -/
  one : q 6 = J.one
  /-- The array of these slices. -/
  two : q 7 = J.two
  /-- The number of blocks. -/
  size : q 8 = BitVec.ofNat 64 k
  /-- The number of slices. -/
  size' : q 9 = BitVec.ofNat 64 k

end BtcLean.Impl.ISA.X86.Chain
