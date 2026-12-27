import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheHolds
import BtcLean.Impl.ISA.RV64.Chain.Coins.ViewStep

/-!
# What `SpendCoin` gives its caller

The coin is in an object of the caller, and the cache stands for a set of coins. This does not
depend on the instruction set.

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)

/-- The cache at `v` had the shape `s`, and the view below had the ranges `G`. The call has used
the ranges `S`. The cache stands for `coins` now, and the object at `a` has the coin `c`. -/
def Taken (p : Permissions) (H : Heap (Data p)) (slots : Word × Word) (B : CoinBase p H) (v : Word)
    (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (c : Coin) (a : Word) (S : List (Word × Nat)) (m : Memory) (heap : Memory) : Prop :=
  ∃ z G' d, CacheHolds p H slots B v coins z w under G' heap ∧
    ViewStep p H (cacheRoom B v) (s.ranges v ++ G) S (B.cost + 7) m
      (z.ranges v ++ G' ++ coinBlock d c) heap ∧
    TempCoin p H a c d heap ∧ ∀ b ∈ coinBlock d c, ∀ f ∈ z.ranges v ++ G', Apart f b

end BtcLean.Impl.ISA.RV64.Chain
