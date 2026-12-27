import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# The conditions of the function that adds an entry to a coin cache on x86-64

`_M_insert_unique_node` gets a node that is not in the table yet. It enlarges the table if the
growth policy says so, and links the node into its bucket.

Checked claims:

* `InsertNodeSite.lone_off`: the ranges of the cache other than cells of the pool are apart from
  the new node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheEntryAt CacheShape Entry entryLimit outPointHash
  poolParts reserve)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function is at its entry with the cache at `v` and the new entry `e`. -/
structure InsertNodeSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (v : Word)
    (s : CacheShape) (e : Entry) (fs : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4360#64, 4360)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - 4360#64) 4368
  /-- The cache. -/
  cache : CacheAt (user p) H v s m
  /-- The cache is not on the stack. -/
  off : ∀ f ∈ s.ranges v, Apart (r 4 - 4360#64, 4368) f
  /-- The node is the only cell of the pool that holds no entry. -/
  extra : s.extra = [e.range]
  /-- The new entry. -/
  entry : CacheEntryAt (user p) H e m
  /-- It has no coin. -/
  blank : e.coin = none
  /-- It has no flags. -/
  plain : e.dirty = false ∧ e.fresh = false
  /-- Its outpoint is new. -/
  new : ∀ d ∈ s.entries, d.key ≠ e.key
  /-- The table. -/
  table : r 7 = v + 368#64
  /-- The bucket. -/
  bucket : r 6 = BitVec.ofNat 64 (s.bucketOf e.key)
  /-- The hash code. -/
  code : r 2 = outPointHash s.k0 s.k1 e.key
  /-- The node. -/
  node : r 1 = e.node
  /-- One node is new. -/
  one : r 8 = 1#64
  /-- The cache has less than the highest number of entries. -/
  less : s.entries.length < entryLimit
  /-- There is room for all larger arrays. -/
  room : ∃ k, H.room m (k + reserve s.count)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {e : Entry} {r : Nat → Word} {q : Word × Nat} {m : Memory}

/-- The node is a cell of the pool. -/
theorem InsertNodeSite.lone (site : InsertNodeSite p lib H v s e fs r m) :
    e.range ∈ s.small ++ s.extra :=
  List.mem_append_right _ (site.extra ▸ .head _)

/-- A range that is apart from the pool is apart from the new node. -/
theorem InsertNodeSite.lone_off (site : InsertNodeSite p lib H v s e fs r m)
    (off : ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f) : Apart q e.range :=
  site.cache.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell site.lone)) off

/-- The pool is not on the stack. -/
theorem InsertNodeSite.pool_off (site : InsertNodeSite p lib H v s e fs r m) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart (r 4 - 4360#64, 4368) f :=
  site.cache.off_pool site.off

end BtcLean.Impl.ISA.X86.Chain
