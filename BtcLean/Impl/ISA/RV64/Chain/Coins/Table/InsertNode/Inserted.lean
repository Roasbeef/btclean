import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Site

/-!
# The result of the function that adds an entry to a coin cache
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The cache at `v` had the parts `s`. Now it has the parts `z` with the new entry `e`. The step
from the memory `m` to the memory `out` has used the stack below the address `a`. -/
structure InsertedAs (p : Permissions) (H : Heap (Data p)) (v : Word) (s : CacheShape) (e : Entry)
    (a : Word) (m : Memory) (z : CacheShape) (c : Nat) (out : Memory) : Prop where
  /-- The cache. -/
  cache : CacheAt p H v z out
  /-- The entries. -/
  order : z.entries.Perm (e :: s.entries)
  /-- The key of the hash function, the pool and the ring are the same. -/
  same : z.k0 = s.k0 ∧ z.k1 = s.k1 ∧ z.pool = s.pool ∧ z.ring = s.ring
  /-- Every cell of the pool holds an entry. -/
  extra : z.extra = []
  /-- What has changed. -/
  step : Through H H.room (s.ranges v) [(a - 4352#64, 4352)] c m out
  /-- The cost comes out of the reserve. -/
  cost : c + reserve z.count ≤ reserve s.count
  /-- The ranges of the cache. -/
  spread : Spread H m (s.ranges v) (z.ranges v)
  /-- The other words of the object. -/
  low : Copy m out v v 392

end BtcLean.Impl.ISA.RV64.Chain
