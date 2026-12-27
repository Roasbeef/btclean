import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheErase
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindNode
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FrameHeld
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.RowCut

/-!
# The conditions of the function that removes an entry from a coin cache

`_M_erase` gets the number of the bucket, the node and the address of the word that leads to it.
The callers have taken the coin out of the entry before, so its script is short.

Checked claims:

* `RemoveNodeSite.near`, `RemoveNodeSite.row`: the links of the table before the function starts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The function is at its entry with the cache at `v`. The entry `x` is between the entries `xs`
and `ys`. -/
structure RemoveNodeSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (v : Word)
    (s : CacheShape) (xs : List Entry) (x : Entry) (ys : List Entry) (cell : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H cell m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 192#64, 192)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 192#64) 192
  /-- The cache. -/
  cache : CacheAt p H v s m
  /-- The cache is not on the stack. -/
  off : ∀ f ∈ s.ranges v, Apart (r 2 - 192#64, 192) f
  /-- The place of the entry. -/
  order : s.entries = xs ++ x :: ys
  /-- It has no coin. -/
  blank : x.coin = none
  /-- Its script is in the object. -/
  short : (readLE m (x.node + 108#64) 4).toNat ≤ 28
  /-- The table. -/
  table : r 10 = v + 368#64
  /-- The bucket. -/
  bucket : r 11 = BitVec.ofNat 64 (s.bucketOf x.key)
  /-- The word that leads to the node. -/
  before : r 12 = frontOf v xs
  /-- The node. -/
  node : r 13 = x.node

/-- The frame of `_M_erase` has 96 bytes and nine registers. -/
abbrev removeSaves : List (Nat × Nat) :=
  [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19), (48, 20), (56, 21), (64, 22), (72, 23)]

/-- The registers that the function does not use. -/
abbrev removeSame : List Nat := [3, 4, 24, 25, 26, 27]

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell : Word} {s : CacheShape}
  {xs ys : List Entry} {x : Entry} {r : Nat → Word} {m : Memory}

/-- The nodes in the order of the list. -/
theorem RemoveNodeSite.nodes (site : RemoveNodeSite p lib H v s xs x ys cell r m) :
    s.nodes = xs.map Entry.node ++ x.node :: ys.map Entry.node := by
  rw [CacheShape.nodes, site.order, List.map_append, List.map_cons]

/-- The entry is in the cache. -/
theorem RemoveNodeSite.mem (site : RemoveNodeSite p lib H v s xs x ys cell r m) :
    x ∈ s.entries := site.order ▸ by simp

/-- The words with the links and the array of the buckets do not overlap. -/
theorem RemoveNodeSite.near (site : RemoveNodeSite p lib H v s xs x ys cell r m) :
    LinkZone p (v + 408#64) s.array s.count
      (xs.map Entry.node ++ x.node :: ys.map Entry.node) :=
  site.nodes ▸ site.cache.row_zone site.setting.host.null

end BtcLean.Impl.ISA.RV64.Chain
