import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode.Frame

/-!
# The function that makes a node can cut a cell off the last chunk

The unused end of the last chunk is large enough. It is the old one, or the function has asked
for a new chunk.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The unused end `rest'` has room for a cell of 120 bytes. -/
structure NodeReady (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (cell : Word) (rest' : Word × Nat) (r u : Nat → Word) (m heap : Memory) : Prop extends
    NodeFrame p lib H cell (poolIdle P free rest links) 6 r u m heap where
  /-- The address of the pool. -/
  u8 : u 8 = P
  /-- The start of the end. -/
  u10 : u 10 = rest'.1
  /-- It is large enough. -/
  large : 120 ≤ rest'.2
  /-- The pool. -/
  pooled : ∃ free' links' chunks', PoolAt p H P cells free' rest' links' chunks' heap ∧
    Spread H m (poolParts P links chunks) (poolParts P links' chunks')
  /-- The end was idle or not in use. -/
  origin : (∃ c ∈ poolIdle P free rest links, Part rest' c) ∨ Unused H m rest'

end BtcLean.Impl.ISA.RV64.Chain
