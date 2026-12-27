import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.SpendCoin.Finish

/-!
# `SpendCoin` of Core's coin cache

`CCoinsViewCache::SpendCoin` takes the coin of an outpoint out of the cache and gives it to the
caller. The cache is on top of any view with a correct `GetCoin`.

Checked claims:

* `leads_spendCoin`: the function returns 1, the object of the caller has the coin, and the cache
  stands for the coins without this one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {k : Nat} {cell : Word} {r : Nat → Word} {m : Memory}

/-- The registers that the test of the flags does not change. -/
private abbrev kept : List Nat := [2, 3, 4, 8, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27]

set_option maxRecDepth 65536 in
/-- `SpendCoin` for an outpoint that has a coin. -/
theorem leads_spendCoin (gets : GetsCoins B k lib m)
    (site : TakeSite p lib H B v coins s w under G o c k cell r m) :
    Leads p lib ⟨coreRV64SpendCoinBase, r, m⟩ (TakeDone p H B v coins s w under G o c k r m) := by
  refine (spendStart gets site).bind fun t hold => ?_
  obtain ⟨at_, started⟩ := hold
  obtain ⟨_, u, heap⟩ := t
  dsimp only at at_ started
  subst at_
  refine (spendMove site started).bind fun t hold => ?_
  obtain ⟨at_, frame, z, G', xs, e, ys, d, order, key, u8, means, size, moved, cache, below, step,
    gap⟩ := hold
  obtain ⟨_, q, out⟩ := t
  dsimp only at at_ frame u8 size moved cache below step gap
  subst at_
  have entry := cache.entries e.lend (by simp [CacheShape.renewed])
  have own := entry.own
  change Owned p.readable p.writable 8 (e.node, 120) at own
  have flags : readLE out (e.node + 64#64) 1 = e.flags := entry.flags
  have once : (z.entries.map Entry.key).Nodup := by
    have := cache.distinct
    simpa [CacheShape.renewed, order] using this
  have go (u : Nat → Word) (same : Keeps kept u q) :
      SpendFrame p lib H cell v r u out ∧ u 8 = e.node := by
    have keep {i : Nat} (mem : i ∈ kept) : u i = q i := same i mem
    exact ⟨⟨frame.held.after .refl (fun _ _ => rfl) (keep (by decide))
      fun i mem => keep (by revert i; decide), (keep (by decide)).trans frame.u9,
      (keep (by decide)).trans frame.u19, (keep (by decide)).trans frame.u20⟩,
      (keep (by decide)).trans u8⟩
  have code' := frame.held.setting.code .spendCoin
  have word : e.flags = (if e.dirty then 1#64 else 0#64) + if e.fresh then 2#64 else 0#64 := rfl
  cases fresh : e.fresh with
  | true =>
    have bit : e.flags &&& 2#64 ≠ 0#64 := by
      rw [word, fresh]
      cases e.dirty <;> decide
    rv_run code' 150
    rw [ite_eq_right bit]
    refine leads_known (known := fun u => u 15 = e.flags ∧ Keeps kept u q) ⟨by rv_fact, by
      rv_keeps⟩ ?_
    rintro u ⟨u15, same⟩
    obtain ⟨frame', u8'⟩ := go u same
    exact spendErase site frame' order once key u8' means size moved cache below step gap fresh
  | false =>
    have bit : e.flags &&& 2#64 = 0#64 := by
      rw [word, fresh]
      cases e.dirty <;> decide
    rv_run code' 202
    rw [ite_eq_left bit]
    refine leads_known (known := fun u => u 15 = e.flags ∧ Keeps kept u q) ⟨by rv_fact, by
      rv_keeps⟩ ?_
    rintro u ⟨u15, same⟩
    obtain ⟨frame', u8'⟩ := go u same
    exact spendKeep site frame' order once key u8' u15 means size moved cache below step
      gap fresh

end BtcLean.Impl.ISA.RV64.Chain
