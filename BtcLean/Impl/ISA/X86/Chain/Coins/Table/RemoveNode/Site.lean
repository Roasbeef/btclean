import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RemoveNode.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# The conditions of the function that removes an entry from a coin cache on x86-64

`_M_erase` gets the number of the bucket, the node and the address of the word that leads to it.
The callers have taken the coin out of the entry before, so its script is short.

Checked claims:

* `RemoveNodeSite.near`: the links of the table before the function starts.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Entry LinkZone frontOf)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function is at its entry with the cache at `v`. The entry `x` is between the entries `xs`
and `ys`. -/
structure RemoveNodeSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (v : Word)
    (s : CacheShape) (xs : List Entry) (x : Entry) (ys : List Entry) (fs : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 120#64, 120)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - 120#64) 128
  /-- The cache. -/
  cache : CacheAt (user p) H v s m
  /-- The cache is not on the stack. -/
  off : ∀ f ∈ s.ranges v, Apart (r 4 - 120#64, 128) f
  /-- The place of the entry. -/
  order : s.entries = xs ++ x :: ys
  /-- It has no coin. -/
  blank : x.coin = none
  /-- Its script is in the object. -/
  short : (readLE m (x.node + 108#64) 4).toNat ≤ 28
  /-- The table. -/
  table : r 7 = v + 368#64
  /-- The bucket. -/
  bucket : r 6 = BitVec.ofNat 64 (s.bucketOf x.key)
  /-- The word that leads to the node. -/
  before : r 2 = frontOf v xs
  /-- The node. -/
  node : r 1 = x.node

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {xs ys : List Entry} {x : Entry} {r : Nat → Word} {m : Memory}

/-- The nodes in the order of the list. -/
theorem RemoveNodeSite.nodes (site : RemoveNodeSite p lib H v s xs x ys fs r m) :
    s.nodes = xs.map Entry.node ++ x.node :: ys.map Entry.node := by
  rw [CacheShape.nodes, site.order, List.map_append, List.map_cons]

/-- The entry is in the cache. -/
theorem RemoveNodeSite.mem (site : RemoveNodeSite p lib H v s xs x ys fs r m) :
    x ∈ s.entries := site.order ▸ by simp

/-- The words with the links and the array of the buckets do not overlap. -/
theorem RemoveNodeSite.near (site : RemoveNodeSite p lib H v s xs x ys fs r m) :
    LinkZone (user p) (v + 408#64) s.array s.count
      (xs.map Entry.node ++ x.node :: ys.map Entry.node) :=
  site.nodes ▸ site.cache.row_zone fun zero => site.setting.host.null zero.2

end BtcLean.Impl.ISA.X86.Chain
