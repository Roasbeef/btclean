import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolRefill
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Frame

/-!
# The function that makes a node holds a cell on x86-64

The cell comes from the list of free cells, from the unused end of the last chunk or from a new
chunk. The three paths meet at the constructor of the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (PoolAt Spread Unused poolIdle poolParts)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function holds the cell of 120 bytes at `x` in RAX. -/
structure NodeHolds (p : Permissions) (lib : Library) (H : Heap (UserData p)) (P fs : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (x : Word) (r u : Nat → Word) (m heap : Memory) : Prop extends
    NodeFrame p lib H P fs (poolIdle P free rest links) 6 r u m heap where
  /-- The address of the cell. -/
  u0 : u 0 = x
  /-- The cell is in use. -/
  pooled : ∃ free' rest' links' chunks',
    PoolAt (user p) H P ((x, 120) :: cells) free' rest' links' chunks' heap ∧
      Spread H m (poolParts P links chunks) (poolParts P links' chunks')
  /-- The cell was idle or not in use. -/
  origin : (∃ c ∈ poolIdle P free rest links, Part (x, 120) c) ∨ Unused H m (x, 120)

end BtcLean.Impl.ISA.X86.Chain
