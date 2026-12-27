import BtcLean.Impl.ISA.RV64.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.VerifyPlace

/-!
  # The registers at the head of the loop that connects blocks on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (cursor)

/-- The loop of reorganizeChain has connected `k` blocks, and the tip is at `t`. The fork is at
`f`. -/
structure ConnectHead (J : RV64.Chain.VerifyPlace) (f t : Word) (k : Nat) (q : Nat → Word) :
  Prop where
  /-- The next element of the list. -/
  next : q 2 = cursor J.ls k
  /-- The number of blocks. -/
  size : q 1 = BitVec.ofNat 64 k
  /-- The fork. -/
  fork : q 3 = f
  /-- The tip. -/
  tip : q 0 = t

end BtcLean.Impl.ISA.X86.Chain
