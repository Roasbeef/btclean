import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.Ask

/-!
# `FetchCoin` of a coin cache on RV64

`CCoinsViewCache::FetchCoin` as it is in the binary of Bitcoin Core. The function gives the entry
for an outpoint. When the cache has no entry, it asks the view below and keeps the coin. The view
below is any view whose `GetCoin` gives the right coins, so a cache can be on top of a cache.

Checked claims:

* `leads_fetchCoin`: the function returns the entry with the coin of the set that the cache stands
  for, or the null address if the set has no coin. The cache stands for the same set.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {k : Nat}
  {cell : Word} {r : Nat → Word} {m : Memory}

/-- `FetchCoin` for the cache at `v` and the outpoint `o`. -/
theorem leads_fetchCoin (gets : GetsCoins B k lib m)
    (site : FetchSite p lib H B v coins s w under G o k cell r m) :
    Leads p lib ⟨coreRV64FetchCoinBase, r, m⟩ (FetchDone p H B v coins s w under G o k r m) := by
  refine (fetchLook site).bind fun t hold => ?_
  obtain ⟨at_, opened, place, changes⟩ := hold
  obtain ⟨_, u, heap⟩ := t
  dsimp only at at_ opened place changes
  subst at_
  rcases place with ⟨none, absent⟩ | ⟨xs, e, ys, order, key, front⟩
  · refine (fetchNode site opened changes none).bind fun t hold => ?_
    obtain ⟨at_, node⟩ := hold
    obtain ⟨_, u, heap⟩ := t
    subst at_
    refine (fetchInsert site absent node).bind fun t hold => ?_
    obtain ⟨at_, added⟩ := hold
    obtain ⟨_, u, heap⟩ := t
    subst at_
    exact fetchAsk gets site absent added
  · exact fetchFound site opened changes order key front

end BtcLean.Impl.ISA.RV64.Chain
