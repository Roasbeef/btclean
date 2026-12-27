import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheWork
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.Site

/-!
# The conditions of the function that enlarges the table of a coin cache on x86-64

`_M_rehash` gets a new array of buckets, puts every entry into its new bucket and gives the old
array back.

Checked claims:

* `CacheRehashSite.arraySite`: the request for the new array satisfies its conditions.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Since arrayCost part_slice poolParts
  taken_part)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function is at its entry with the cache at `v` and the new number `n` of buckets. -/
structure CacheRehashSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (v : Word)
    (s : CacheShape) (n : Nat) (fs : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4248#64, 4248)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - 4248#64) 4256
  /-- The cache. -/
  cache : CacheAt (user p) H v s m
  /-- The cache is not on the stack. -/
  off : ∀ f ∈ s.ranges v, Apart (r 4 - 4248#64, 4256) f
  /-- The table. -/
  table : r 7 = v + 368#64
  /-- The new number of buckets. -/
  count : r 6 = BitVec.ofNat 64 n
  /-- The new array is not the word in the object. -/
  many : 2 ≤ n
  /-- The number has a bound. -/
  few : n ≤ 2 ^ 25
  /-- There is room for the array. -/
  room : ∃ k, H.room m (k + arrayCost n)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {n : Nat} {r w : Nat → Word} {m mid : Memory} {S : List (Word × Nat)} {c : Nat}

/-- The pool is not on the stack. -/
theorem CacheRehashSite.pool_off (h : CacheRehashSite p lib H v s n fs r m) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart (r 4 - 4248#64, 4256) f :=
  h.cache.off_pool h.off

/-- The stack is apart from the ranges that change. -/
theorem CacheRehashSite.work_off (h : CacheRehashSite p lib H v s n fs r m) :
    ∀ w ∈ BtcLean.Impl.ISA.RV64.Chain.workOf v s, Apart w (r 4 - 4248#64, 4256) :=
  h.cache.work_outer (h.off _ (.head _)) h.pool_off

/-- The conditions of the request for the new array. -/
theorem CacheRehashSite.arraySite (site : CacheRehashSite p lib H v s n fs r m)
    (setting : CoinSetting p lib H fs mid) (since : Since H [] S 0 m mid)
    (cache : CacheAt (user p) H v s mid) (link : Canonical (readLE mid (w 4) 8))
    (df : Forward w) (w4 : w 4 = r 4 - 96#64) (w7 : w 7 = v + 384#64)
    (w6 : w 6 = BitVec.ofNat 64 n) :
    ArraySite p lib H s.pool s.cells s.free s.rest s.links s.chunks fs n w mid := by
  have stack := site.stack
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have away := site.off _ (.head _)
  have low : Part (r 4 - 96#64 - 4152#64, 4160) (r 4 - 4248#64, 4256) := by region
  refine ⟨setting, link, df, ?_, ?_, ?_, ?_, ?_, ?_, w6, by have := site.many; omega, site.few,
    cache.pooled, ?_, since.left (by simpa using site.room)⟩
  · rw [w4]
    region
  · rw [w4]
    region
  · rw [w4]
    exact since.owned (taken_part site.stackTaken low)
  · rw [w7]
    region
  · rw [w7]
    exact cache.pool
  · rw [w4, w7]
    exact (away.mono low).mono_right (by region)
  · rw [w4]
    exact fun f mem => (site.pool_off f mem).mono low

end BtcLean.Impl.ISA.X86.Chain
