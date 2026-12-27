import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The registers at the head of the loop that removes blocks on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (cursor)

/-- The loop of reorganizeChain has removed `k` blocks, and the tip is at `t`. The view is at
`p`. -/
structure SwitchHead (J : RV64.Chain.VerifyPlace) (p t : Word) (k : Nat) (q : Nat → Word) :
  Prop where
  /-- The next element of the list. -/
  next : q 2 = cursor J.ds k
  /-- The number of blocks. -/
  size : q 1 = BitVec.ofNat 64 k
  /-- The tip. -/
  tip : q 3 = t
  /-- The view. -/
  view : q 0 = p

end BtcLean.Impl.ISA.X86.Chain
