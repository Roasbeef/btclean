import BtcLean.Impl.ISA.RV64.Chain.BestIndex
import BtcLean.Impl.ISA.RV64.Chain.BestRest
import BtcLean.Impl.ISA.RV64.Chain.BestSlots
import BtcLean.Impl.ISA.RV64.Chain.Go.Pool

/-!
  # The index and the view while btcd's connectBestChain runs

  The function owns the view of the best chain, the status bytes, the set of changed
  nodes and the coins. This is what stays true even if a change of the coins fails.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The function has started with the registers `u`. The best chain has the headers `l`
and the last node `t`, and the nodes have the status `W`. The rest may cost `e`. The
storage `s` is new since the start of the run `A`, or it is a part of `old`. -/
structure BestState (G : Program) (V : IndexView) (S : Given) (A : Activation)
    (old : List (Word × Nat)) (u : Nat → Word) (i v : Word) (s : BestStore) (t : Word)
    (l : List BlockHeader) (W : Word → Word) (depth e : Nat) (q : Nat → Word) (m : Memory) :
    Prop where
  /-- The function is running. -/
  now : Now G S A (u 2 + 18446744073709551328#64) depth
    ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v)
    ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) [] e m
  /-- It owns the storage. -/
  pool : Pool G S A (u 2 + 18446744073709551328#64)
    ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) s.ranges m
  /-- The storage. -/
  fresh : ∀ r ∈ s.ranges, Fresh G A.mem m old r
  /-- The fixed facts about the ranges. -/
  rest : BestRest G S u i v
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551328#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The local variables. -/
  slots : BestSlots S u m
  /-- The index and the view. -/
  index : BestIndex G V S m i v s t l W

end BtcLean.Impl.ISA.RV64.Chain
