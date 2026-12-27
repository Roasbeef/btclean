import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolRefill
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode.Frame

/-!
# The function that makes a node can cut a cell off the last chunk on x86-64

The unused end of the last chunk is large enough. It is the old one, or the function has asked
for a new chunk.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (PoolAt Spread Unused poolIdle poolParts)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The unused end `rest'`, whose address is in RAX, has room for a cell of 120 bytes. -/
structure NodeReady (p : Permissions) (lib : Library) (H : Heap (UserData p)) (P fs : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (rest' : Word × Nat) (r u : Nat → Word) (m heap : Memory) : Prop extends
    NodeFrame p lib H P fs (poolIdle P free rest links) 6 r u m heap where
  /-- The start of the end. -/
  u0 : u 0 = rest'.1
  /-- It is large enough. -/
  large : 120 ≤ rest'.2
  /-- The pool. -/
  pooled : ∃ free' links' chunks', PoolAt (user p) H P cells free' rest' links' chunks' heap ∧
    Spread H m (poolParts P links chunks) (poolParts P links' chunks')
  /-- The end was idle or not in use. -/
  origin : (∃ c ∈ poolIdle P free rest links, Part rest' c) ∨ Unused H m rest'

end BtcLean.Impl.ISA.X86.Chain
