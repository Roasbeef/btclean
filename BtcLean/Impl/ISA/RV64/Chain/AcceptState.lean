import BtcLean.Impl.ISA.RV64.Chain.AcceptFrame
import BtcLean.Impl.ISA.RV64.Chain.AcceptSlots
import BtcLean.Impl.ISA.RV64.Chain.Go.Now

/-!
  # The state of maybeAcceptBlockHeader before it changes the index

  The first part of the function looks up the parent and checks the header. The
  maps of the index and the view of the header chain are inputs of this part.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The function has started with the registers `u` and the memory `m`. The
parent has the node `p`, and the new block has the node `a`. The rest of this
part may cost `e`. -/
structure AcceptState (G : Program) (S : Given) (u : Nat → Word) (m : Memory) (i v p a : Word)
    (cost e : Nat) (q : Nat → Word) (heap : Memory) : Prop where
  /-- The function is running. -/
  now : Now G S ⟨u 2, acceptWrites u i v, cost, m⟩ (u 2 + 18446744073709551368#64) (G.deep + 808)
    ((u 2 + 18446744073709551368#64, 248) :: acceptWrites u i v)
    ((u 2 + 18446744073709551368#64, 248) :: acceptWrites u i v) [] e heap
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551368#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The local variables. -/
  slots : AcceptSlots u p a heap
  /-- The lock of the index is free. -/
  free : readLE heap (i + 40#64) 4 = 0#64
  /-- The lock of the view is free. -/
  free' : readLE heap v 4 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
