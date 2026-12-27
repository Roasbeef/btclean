import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Frame

/-!
# The function that makes a node holds a cell

The cell comes from the list of free cells, from the unused end of the last chunk or from a new
chunk. The three paths meet behind the request.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The function holds the cell of 120 bytes at `x`. -/
structure NodeHolds (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (cell x : Word) (r u : Nat → Word) (m heap : Memory) : Prop extends
    NodeFrame p lib H cell (poolIdle P free rest links) 6 r u m heap where
  /-- The address of the cell. -/
  u10 : u 10 = x
  /-- The cell is in use. -/
  pooled : ∃ free' rest' links' chunks',
    PoolAt p H P ((x, 120) :: cells) free' rest' links' chunks' heap ∧
      Spread H m (poolParts P links chunks) (poolParts P links' chunks')
  /-- The cell was idle or not in use. -/
  origin : (∃ c ∈ poolIdle P free rest links, Part (x, 120) c) ∨ Unused H m (x, 120)

end BtcLean.Impl.ISA.RV64.Chain
