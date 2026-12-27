import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateBuckets
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.Frame

/-!
# The function that makes a bucket array holds its memory on x86-64

The array comes from a list of free cells, from the unused end of the last chunk, from a new chunk
or from `operator new`. The four paths meet at the call of `memset`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ArrayHolds arrayCost poolIdle)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function holds the memory for an array of `n` buckets at the address in RCX. -/
structure ArrayReady (p : Permissions) (lib : Library) (H : Heap (UserData p)) (P fs : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (n : Nat) (b : Word) (r u : Nat → Word) (m heap : Memory) : Prop extends
    ArrayFrame p lib H P fs n (poolIdle P free rest links) (arrayCost n) r u m heap where
  /-- The address of the array. -/
  u1 : u 1 = b
  /-- The memory is in use and was not in use before, or it was idle. -/
  holds : ArrayHolds (user p) H P cells free rest links chunks n m b heap

end BtcLean.Impl.ISA.X86.Chain
