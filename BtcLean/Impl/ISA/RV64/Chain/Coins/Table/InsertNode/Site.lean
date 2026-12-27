import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheKept
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Reserve

/-!
# The conditions of the function that adds an entry to a coin cache

`_M_insert_unique_node` gets a node that is not in the table yet. It enlarges the table if the
growth policy says so, and links the node into its bucket.

Checked claims:

* `CacheEntryAt.lone`: the new entry survives a step that is apart from its contents.
* `InsertNodeSite.lone_off`: the ranges of the cache other than cells of the pool are apart from
  the new node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The function is at its entry with the cache at `v` and the new entry `e`. -/
structure InsertNodeSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (v : Word)
    (s : CacheShape) (e : Entry) (cell : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H cell m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4352#64, 4352)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4352#64) 4352
  /-- The cache. -/
  cache : CacheAt p H v s m
  /-- The cache is not on the stack. -/
  off : ∀ f ∈ s.ranges v, Apart (r 2 - 4352#64, 4352) f
  /-- The node is the only cell of the pool that holds no entry. -/
  extra : s.extra = [e.range]
  /-- The new entry. -/
  entry : CacheEntryAt p H e m
  /-- It has no coin. -/
  blank : e.coin = none
  /-- It has no flags. -/
  plain : e.dirty = false ∧ e.fresh = false
  /-- Its outpoint is new. -/
  new : ∀ d ∈ s.entries, d.key ≠ e.key
  /-- The table. -/
  table : r 10 = v + 368#64
  /-- The bucket. -/
  bucket : r 11 = BitVec.ofNat 64 (s.bucketOf e.key)
  /-- The hash code. -/
  code : r 12 = outPointHash s.k0 s.k1 e.key
  /-- The node. -/
  node : r 13 = e.node
  /-- One node is new. -/
  one : r 14 = 1#64
  /-- The cache has less than the highest number of entries. -/
  less : s.entries.length < entryLimit
  /-- There is room for all larger arrays. -/
  room : ∃ k, H.room m (k + reserve s.count)

/-- The frame of `_M_insert_unique_node` has 96 bytes and seven registers. -/
abbrev insertSaves : List (Nat × Nat) :=
  [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19), (48, 20), (56, 21)]

/-- The registers that the function does not use. -/
abbrev insertSame : List Nat := [3, 4, 22, 23, 24, 25, 26, 27]

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell : Word} {s : CacheShape}
  {e : Entry} {r : Nat → Word} {F T : List (Word × Nat)} {R : Memory → Nat → Prop} {k : Nat}
  {q : Word × Nat} {m heap : Memory}

/-- An entry without a coin survives a step that is apart from its contents. -/
theorem CacheEntryAt.lone (h : CacheEntryAt p H e m) (blank : e.coin = none)
    (step : Through H R F T k m heap) (gone : ∀ f ∈ F, Apart f e.range)
    (off : ∀ q ∈ F ++ T, Apart q (e.node + 8#64, 112)) : CacheEntryAt p H e heap := by
  refine h.through step (step.owned h.taken gone) fun b part q inside => ?_
  simp only [Entry.body, Entry.blocks, blank, List.mem_cons, List.not_mem_nil, or_false] at part
  rcases part with rfl | rfl
  · exact (off q inside).mono_right (.head (by omega))
  · exact (off q inside).mono_right (by region)

/-- The node is a cell of the pool. -/
theorem InsertNodeSite.lone (site : InsertNodeSite p lib H v s e cell r m) :
    e.range ∈ s.small ++ s.extra :=
  List.mem_append_right _ (site.extra ▸ .head _)

/-- A range that is apart from the pool is apart from the new node. -/
theorem InsertNodeSite.lone_off (site : InsertNodeSite p lib H v s e cell r m)
    (off : ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f) : Apart q e.range :=
  site.cache.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell site.lone)) off

/-- The pool is not on the stack. -/
theorem InsertNodeSite.pool_off (site : InsertNodeSite p lib H v s e cell r m) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart (r 2 - 4352#64, 4352) f :=
  fun f mem => site.off f (.tail _ (List.mem_append_left _ mem))

end BtcLean.Impl.ISA.RV64.Chain
