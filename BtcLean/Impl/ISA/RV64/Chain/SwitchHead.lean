import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The registers at the head of the loop that removes blocks
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- The loop of reorganizeChain has removed `k` blocks, and the tip is at `t`. The view is at
`p`. -/
structure SwitchHead (J : VerifyPlace) (p t : Word) (k : Nat) (q : Nat → Word) : Prop where
  /-- The next element of the list. -/
  next : q 5 = cursor J.ds k
  /-- The number of blocks. -/
  size : q 6 = BitVec.ofNat 64 k
  /-- The tip. -/
  tip : q 7 = t
  /-- The view. -/
  view : q 10 = p

end BtcLean.Impl.ISA.RV64.Chain
