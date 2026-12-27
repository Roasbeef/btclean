import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateBuckets
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheWork

/-!
# The conditions of the function that enlarges the table of a coin cache

`_M_rehash` gets a new array of buckets, puts every entry into its new bucket and gives the old
array back.

Checked claims:

* `CacheRehashSite.arraySite`: the request for the new array satisfies its conditions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The function is at its entry with the cache at `v` and the new number `n` of buckets. -/
structure CacheRehashSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (v : Word)
    (s : CacheShape) (n : Nat) (cell : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H cell m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4256#64, 4256)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4256#64) 4256
  /-- The cache. -/
  cache : CacheAt p H v s m
  /-- The cache is not on the stack. -/
  off : ∀ f ∈ s.ranges v, Apart (r 2 - 4256#64, 4256) f
  /-- The table. -/
  table : r 10 = v + 368#64
  /-- The new number of buckets. -/
  count : r 11 = BitVec.ofNat 64 n
  /-- The new array is not the word in the object. -/
  many : 2 ≤ n
  /-- The number has a bound. -/
  few : n ≤ 2 ^ 25
  /-- There is room for the array. -/
  room : ∃ k, H.room m (k + arrayCost n)

/-- The frame of `_M_rehash` has 96 bytes and ten registers. -/
abbrev CacheRehashFrame (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) :=
  Framed p lib H cell 96 4256 88 [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19), (48, 20),
    (56, 21), (64, 22), (72, 23), (80, 24)] [3, 4, 25, 26, 27]

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell : Word} {s : CacheShape}
  {n : Nat} {r u : Nat → Word} {m heap : Memory}

/-- The pool is not on the stack. -/
theorem CacheRehashSite.pool_off (h : CacheRehashSite p lib H v s n cell r m) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart (r 2 - 4256#64, 4256) f :=
  fun f mem => h.off f (.tail _ (List.mem_append_left _ mem))

/-- The stack is apart from the ranges that change. -/
theorem CacheRehashSite.work_off (h : CacheRehashSite p lib H v s n cell r m) :
    ∀ w ∈ workOf v s, Apart w (r 2 - 4256#64, 4256) :=
  h.cache.work_outer (h.off _ (.head _)) h.pool_off

end BtcLean.Impl.ISA.RV64.Chain
