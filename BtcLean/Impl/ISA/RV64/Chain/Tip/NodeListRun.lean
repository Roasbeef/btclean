import BtcLean.Impl.ISA.RV64.Chain.Tip.TipRun
import BtcLean.Impl.ISA.RV64.Chain.Tip.ViewShell

/-!
  # The return of the list of chunks of a coin view in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The program has returned all chunks. The pointer `b` leads to the nodes of the chunks `cs`,
which it has not returned. -/
structure NodeListRun (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (cell : Word) (r : Nat → Word) (m : Memory) (Q : Word × Nat)
    (rs : List (Word × Nat)) (i : Stage) (V : ChainView) (R as bs : List (Word × Nat)) (n : Nat)
    (v : Word) (cs : List (Word × (Word × Nat))) (b : Word) (heap : Memory) : Prop where
  /-- The memory. -/
  run : TipRun p lib H W K cell r m Q rs i V R (as ++ ((v, 456) :: (chunkNodes cs ++ bs))) n heap
  /-- The rest of the list. -/
  rest : ChunkWalk p H heap (v + 64#64) b cs

end BtcLean.Impl.ISA.RV64.Chain
