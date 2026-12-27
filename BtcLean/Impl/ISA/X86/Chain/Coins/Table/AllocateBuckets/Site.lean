import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateBuckets
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# The conditions of a new bucket array of a coin cache on x86-64

`_M_allocate_buckets` gets the allocator of the table, which holds the address of the pool, and
the number of buckets. An array of at most 144 bytes comes from the pool.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (PoolAt arrayCost poolParts)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function is at its entry with the pool at `P` and the number `n` of buckets. -/
structure ArraySite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (P : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (fs : Word) (n : Nat) (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4152#64, 4152)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - 4152#64) 4160
  /-- The allocator of the table. -/
  owner : Shown (reads p) 8 (r 7, 8)
  /-- It holds the address of the pool. -/
  pool : readLE m (r 7) 8 = P
  /-- It is not on the stack of the function. -/
  zero : Apart (r 4 - 4152#64, 4160) (r 7, 8)
  /-- The number of buckets. -/
  count : r 6 = BitVec.ofNat 64 n
  /-- There is a bucket. -/
  some : 0 < n
  /-- The number has a bound. -/
  few : n ≤ 2 ^ 25
  /-- The pool. -/
  pooled : PoolAt (user p) H P cells free rest links chunks m
  /-- The pool is not on the stack. -/
  stackOff : ∀ f ∈ poolParts P links chunks, Apart (r 4 - 4152#64, 4160) f
  /-- There is room for the array. -/
  room : ∃ k, H.room m (k + arrayCost n)

end BtcLean.Impl.ISA.X86.Chain
