import BtcLean.Impl.ISA.X86.Chain.Coins.Table.SpendCoin.Finish

/-!
# `SpendCoin` of a coin cache of Core on x86-64

`CCoinsViewCache::SpendCoin` takes the coin of an outpoint out of the cache and gives it to the
caller. The cache is on top of any view with a correct `GetCoin`.

Checked claims:

* `leads_spendCoin`: the function returns 1, the object of the caller has the coin, and the cache
  stands for the coins without this one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape CoinBase Entry)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint}
  {c : Coin} {k : Nat} {r : Nat → Word} {f : Flags} {m : Memory}

/-- `SpendCoin` for an outpoint that has a coin. The view below gets `k` bytes of stack. -/
theorem leads_spendCoin (gets : GetsCoins B k lib fs m)
    (site : TakeSite p lib H B v coins s w under G o c k fs r m) :
    Leads p lib ⟨coreAMD64SpendCoinBase, r, f, m, fs⟩
      (TakeDone p H B v coins s w under G o c k fs r f m) := by
  refine (spendStart (f := f) gets site).bind fun t hold => ?_
  obtain ⟨at_, fsb, started⟩ := hold
  obtain ⟨_, u, g, heap, seg⟩ := t
  change seg = fs at fsb
  dsimp only at at_ started
  subst at_ fsb
  refine (spendMove site started).bind fun t hold => ?_
  obtain ⟨at_, fsb, frame, z, G', xs, e, ys, d, order, key, u3, means, size, moved, cache, below,
    step, gap⟩ := hold
  obtain ⟨_, q, g', out, seg'⟩ := t
  change seg' = seg at fsb
  dsimp only at at_ frame u3 size moved cache below step gap
  subst at_ fsb
  have once : (z.entries.map Entry.key).Nodup := by
    have := cache.distinct
    simpa [CacheShape.renewed, order] using this
  cases fresh : e.fresh with
  | true =>
    exact spendErase site frame order once key u3 means size moved cache below step gap fresh
  | false =>
    exact spendKeep site frame order once key u3 means size moved cache below step gap fresh

end BtcLean.Impl.ISA.X86.Chain
