import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.Frame

/-!
# The unused end of a chunk has room for a bucket array on x86-64

The end of the last chunk, or a new chunk, is large enough. The function cuts the array off it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (PoolAt Spread Unused poolIdle poolParts)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The unused end `rest'` of the last chunk has room for `n` buckets. Its address is in RCX and
the size of the array in RBP. -/
structure ArrayEnd (p : Permissions) (lib : Library) (H : Heap (UserData p)) (P fs : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (n : Nat) (rest' : Word × Nat) (r u : Nat → Word) (m heap : Memory) : Prop extends
    ArrayFrame p lib H P fs n (poolIdle P free rest links) 6 r u m heap where
  /-- The address of the unused end. -/
  u1 : u 1 = rest'.1
  /-- The size of the array. -/
  u5 : u 5 = BitVec.ofNat 64 (8 * n)
  /-- It has room for the array. -/
  large : 8 * n ≤ rest'.2
  /-- The pool. -/
  pooled : ∃ free' links' chunks',
    PoolAt (user p) H P cells free' rest' links' chunks' heap ∧
      Spread H m (poolParts P links chunks) (poolParts P links' chunks')
  /-- The end was idle or not in use. -/
  origin : (∃ c ∈ poolIdle P free rest links, Part rest' c) ∨ Unused H m rest'

end BtcLean.Impl.ISA.X86.Chain
