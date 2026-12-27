import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The registers at the head of the loop that connects blocks
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- The loop of reorganizeChain has connected `k` blocks, and the tip is at `t`. The fork is at
`f`. -/
structure ConnectHead (J : VerifyPlace) (f t : Word) (k : Nat) (q : Nat → Word) : Prop where
  /-- The next element of the list. -/
  next : q 5 = cursor J.ls k
  /-- The number of blocks. -/
  size : q 6 = BitVec.ofNat 64 k
  /-- The fork. -/
  fork : q 7 = f
  /-- The tip. -/
  tip : q 8 = t

end BtcLean.Impl.ISA.RV64.Chain
