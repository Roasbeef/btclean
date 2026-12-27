import BtcLean.Impl.ISA.RV64.Chain.AcceptRest
import BtcLean.Impl.ISA.RV64.Chain.AcceptSlots
import BtcLean.Impl.ISA.RV64.Chain.Go.Pool
import BtcLean.Impl.ISA.RV64.Chain.HeadersAt

/-!
  # The state of maybeAcceptBlockHeader while it changes the header chain

  The function owns the maps of the index and the view of the header chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go

/-- The function has started with the registers `u`. The parent has the node `p`,
and the new block has the node `a`. The rest may cost `e`. The storage `s` is new
since the start of the run `A`, or it is a part of `old`. -/
structure AcceptRun (G : Program) (V : IndexView) (P : HeaderChainParams) (S : Given)
    (A : Activation) (old : List (Word × Nat)) (u : Nat → Word) (i v p a : Word) (s : HeaderStore)
    (T : Hash256 → List BlockHeader) (H : Hash256) (e : Nat) (q : Nat → Word) (m : Memory) :
    Prop where
  /-- The function is running. -/
  now : Now G S A (u 2 + 18446744073709551368#64) (G.deep + 808)
    ((u 2 + 18446744073709551368#64, 248) :: acceptRanges u i v s.array s.room)
    ((u 2 + 18446744073709551368#64, 248) :: acceptRanges u i v s.array s.room) [] e m
  /-- It owns the maps of the index. -/
  pool : Pool G S A (u 2 + 18446744073709551368#64)
    ((u 2 + 18446744073709551368#64, 248) :: acceptRanges u i v s.array s.room)
    (s.map ++ s.marks) m
  /-- The storage. -/
  fresh : ∀ r ∈ s.ranges, Fresh G A.mem m old r
  /-- The fixed facts about the ranges. -/
  rest : AcceptRest G u i v s.array s.room
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551368#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The local variables. -/
  slots : AcceptSlots u p a m
  /-- The index and the header chain. -/
  store : HeadersAt G V P S m i v s T H

end BtcLean.Impl.ISA.RV64.Chain
