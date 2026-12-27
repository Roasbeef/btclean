import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheHolds

/-!
# What a call of `FetchCoin` gives

The function returns the address of the entry for an outpoint, or the null address if no view has
a coin for it. These facts are the same for both machines.

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)

/-- The cache at `v` had the shape `s`, and the view below had the ranges `G`. The call has used
the stack `S`. The cache stands for the same set, and `a` is the address of the entry for `o`. -/
def Fetched (p : Permissions) (H : Heap (Data p)) (slots : Word × Word) (B : CoinBase p H)
    (v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat)) (o : OutPoint) (S : Word × Nat) (m : Memory) (a : Word)
    (heap : Memory) : Prop :=
  ∃ z G', CacheHolds p H slots B v coins z w under G' heap ∧
    ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [S] (B.cost + 7) m (z.ranges v ++ G') heap ∧
    (a = 0#64 ∧ coins.lookup o = none ∨ ∃ e ∈ z.entries, e.key = o ∧ a = e.node)

end BtcLean.Impl.ISA.RV64.Chain
