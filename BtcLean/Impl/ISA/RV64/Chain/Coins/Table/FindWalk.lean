import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindFrame

/-!
# The walk through a bucket of a coin cache

The lookup holds the address of an entry and of the word that leads to it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The function is at the entry with the node `x`. The word at `l` leads to it. -/
structure FindWalk (p : Permissions) (lib : Library) (H : Heap (Data p)) (v : Word)
    (s : CacheShape) (o : OutPoint) (cell : Word) (r : Nat → Word) (l x : Word)
    (u : Nat → Word) (m heap : Memory) : Prop extends FindFrame p lib H cell r u m heap where
  /-- The cache. -/
  cache : CacheAt p H v s heap
  /-- The outpoint. -/
  point : OutPointAt p (r 12) o heap
  /-- The node. -/
  u8 : u 8 = x
  /-- The table. -/
  u9 : u 9 = v + 368#64
  /-- The word that leads to the node. -/
  u18 : u 18 = l
  /-- The outpoint. -/
  u19 : u 19 = r 12
  /-- The bucket. -/
  u20 : u 20 = BitVec.ofNat 64 (s.bucketOf o)

end BtcLean.Impl.ISA.RV64.Chain
