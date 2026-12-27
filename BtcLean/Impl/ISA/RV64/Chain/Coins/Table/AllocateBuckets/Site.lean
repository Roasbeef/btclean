import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Framed
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolRefill

/-!
# The conditions of a new bucket array of a coin cache

`_M_allocate_buckets` gets the allocator of the table, which holds the address of the pool, and
the number of buckets. An array of at most 144 bytes comes from the pool.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The room that an array of `n` buckets needs. -/
def arrayCost (n : Nat) : Nat := if n ≤ 18 then 6 else units (8 * n)

/-- The function is at its entry with the pool at `P` and the number `n` of buckets. -/
structure ArraySite (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (cell : Word) (n : Nat) (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H cell m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4160#64, 4160)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4160#64) 4160
  /-- The allocator of the table. -/
  owner : Shown p.readable 8 (r 10, 8)
  /-- It holds the address of the pool. -/
  pool : readLE m (r 10) 8 = P
  /-- It is not on the stack of the function. -/
  zero : Apart (r 2 - 4160#64, 4160) (r 10, 8)
  /-- The number of buckets. -/
  count : r 11 = BitVec.ofNat 64 n
  /-- There is a bucket. -/
  some : 0 < n
  /-- The number has a bound. -/
  few : n ≤ 2 ^ 25
  /-- The pool. -/
  pooled : PoolAt p H P cells free rest links chunks m
  /-- The pool is not on the stack. -/
  stackOff : ∀ f ∈ poolParts P links chunks, Apart (r 2 - 4160#64, 4160) f
  /-- There is room for the array. -/
  room : ∃ k, H.room m (k + arrayCost n)

end BtcLean.Impl.ISA.RV64.Chain
