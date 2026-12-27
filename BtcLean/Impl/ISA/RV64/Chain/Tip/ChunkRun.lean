import BtcLean.Impl.ISA.RV64.Chain.Tip.TipRun
import BtcLean.Impl.ISA.RV64.Chain.Tip.ViewShell

/-!
  # The return of the chunks of a coin view in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The program has returned the chunks `ds`. The pointer `b` leads to the nodes of the chunks
`cs`. -/
structure ChunkRun (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (cell : Word) (r : Nat → Word) (m : Memory) (Q : Word × Nat)
    (rs : List (Word × Nat)) (i : Stage) (V : ChainView) (R as bs : List (Word × Nat)) (n : Nat)
    (v : Word) (ds cs : List (Word × (Word × Nat))) (a b : Word) (heap : Memory) : Prop where
  /-- The memory. -/
  run : TipRun p lib H W K cell r m Q rs i V R
    (as ++ ((v, 456) :: (chunkNodes ds ++ (chunkParts cs ++ bs)))) n heap
  /-- The start of the list. -/
  start : readLE heap (v + 64#64) 8 = a
  /-- The whole list. -/
  whole : ChunkWalk p H heap (v + 64#64) a (ds ++ cs)
  /-- The rest of the list. -/
  rest : ChunkWalk p H heap (v + 64#64) b cs
  /-- The remaining chunks. -/
  chunks : ∀ c ∈ cs, H.block heap c.2.1 c.2.2 ∧ 0 < c.2.2 ∧ c.2.1 ≠ 0#64

end BtcLean.Impl.ISA.RV64.Chain
