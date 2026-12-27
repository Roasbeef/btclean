import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Return

/-!
# `GetCoin` of a cache

A cache has the function `GetCoin`, so it can be the view below another cache. Core uses this: the
cache for one block is on top of the cache of the chain state.

Checked claims:

* `giveEntry`: the copy of an entry and the answer.
* `cache_gets`: the machine code of `CCoinsViewCache::GetCoin` gives the coins of the cache if the
  code of the view below does so for its coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H}
  {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {k : Nat} {cell : Word}
  {r u : Nat → Word} {m m₀ heap : Memory} {e : Entry}

/-- The function copies the entry and returns. -/
theorem giveEntry (site : GiveSite p lib H B coins F o k cell r m)
    (frame : GiveFrame p lib H cell r u heap) (start : GiveStarted p H B coins F o k r m u heap)
    (at_ : u 10 = e.node) (entry : CacheEntryAt p H e heap) (settled : e.lent = false)
    (here : coins.lookup o = e.coin)
    (off : ∀ q ∈ giveRanges r, Apart q e.range ∧ ∀ b ∈ e.blocks, Apart q b) :
    Leads p lib ⟨coreRV64CacheGetCoinBase + 48#64, u, heap⟩
      (GetBack (cacheBase B) (k + 208) r coins F o m) := by
  have call := start.call site
  have empty := start.empty site
  have coin := entry.coin
  unfold EntryCoin at coin
  split at coin
  · rename_i gone
    obtain ⟨value, size⟩ := coin.resolve_left (by simp [settled])
    rw [BitVec.add_assoc] at size
    have source : CoinSource p H (giveRanges r) e.node _ _ _ _ heap :=
      .ofSpent value size entry.own entry.taken fun q mem => (off q mem).1
    refine (giveCopy call frame source empty at_).bind fun t hold => ?_
    obtain ⟨pc, run, answer, d, copied⟩ := hold
    obtain ⟨_, q, out⟩ := t
    dsimp only at pc run answer copied
    subst pc
    refine giveReturn site run.frame ?_
    rw [answer]
    exact start.spent site (here.trans gone) run.since run.still copied
  · rename_i c some
    have source : CoinSource p H (giveRanges r) e.node _ _ _ _ heap :=
      .ofCoin coin entry.own entry.taken (site.view.1 o c (here.trans some))
        (fun q mem => (off q mem).1) fun b mem q inside => (off q inside).2 b (by
          rw [Entry.blocks, some]
          exact mem)
    refine (giveCopy call frame source empty at_).bind fun t hold => ?_
    obtain ⟨pc, run, answer, d, copied⟩ := hold
    obtain ⟨_, q, out⟩ := t
    dsimp only at pc run answer copied
    subst pc
    refine giveReturn site run.frame ?_
    rw [answer, foundWord, ite_eq_right coin.unspent]
    exact start.found site (here.trans some) run.since run.still coin.unspent coin.high copied

/-- The registers that the test of the result does not change. -/
private abbrev kept : List Nat := [2, 3, 4, 18, 23, 26, 27]

set_option maxRecDepth 65536 in
/-- `GetCoin` for a cache. -/
theorem leads_giveCoin (gets : GetsCoins B k lib m)
    (site : GiveSite p lib H B coins F o k cell r m) :
    Leads p lib ⟨coreRV64CacheGetCoinBase, r, m⟩
      (GetBack (cacheBase B) (k + 208) r coins F o m) := by
  refine (giveStart gets site).bind fun t hold => ?_
  obtain ⟨at_, frame, start⟩ := hold
  obtain ⟨_, u, heap⟩ := t
  dsimp only at at_ frame start
  subst at_
  have setting := frame.held.setting
  have code' := setting.code .cacheGetCoin
  by_cases u10 : u 10 = 0#64
  · have done := start.missing site u10 setting
    rv_run code' 228
    rv_run code' 228
    refine leads_known (known := fun q => q 10 = 0#64 ∧ Keeps kept q u) ⟨by rv_fact, by
      rv_keeps⟩ ?_
    rintro q ⟨q10, same⟩
    have frame' : GiveFrame p lib H cell r q heap :=
      ⟨frame.held.after .refl (fun _ _ => rfl) (same 2 (by decide))
        fun i mem => same i (by revert i; decide), (same 18 (by decide)).trans frame.u18,
        (same 23 (by decide)).trans frame.u23⟩
    exact giveReturn site frame' (by rw [q10]; exact done)
  · have whole := start
    obtain ⟨z, w, under, G, holds, step, found⟩ := start
    obtain ⟨e, mem, key, at_⟩ := found.resolve_left fun both => u10 both.1
    have off := GiveStarted.off site step
    have entry := holds.cache.entries e mem
    have inside : ∀ q ∈ giveRanges r, Apart q e.range ∧ ∀ b ∈ e.blocks, Apart q b :=
      fun q here =>
        have clear := fun f mem => off q here f (List.mem_append_left _ mem)
        ⟨holds.cache.node_off mem clear, CacheShape.block_off mem clear⟩
    rv_run code' 48
    rw [ite_eq_right (at_ ▸ u10)]
    refine leads_known (known := fun q => q = u) rfl ?_
    rintro q rfl
    exact giveEntry site frame whole at_ entry (holds.means.settled e mem)
      (key ▸ holds.means.here e mem) inside

/-- The machine code of `GetCoin` gives the coins of the cache. -/
theorem cache_gets (setting : CoinSetting p lib H cell m₀) (gets : GetsCoins B k lib m₀)
    (deep : 4352 ≤ k) (round : k % 16 = 0) : GetsCoins (cacheBase B) (k + 208) lib m₀ :=
  fun same site => leads_giveCoin (gets.frozen same)
    ⟨site, setting.frozen same, deep, round⟩

end BtcLean.Impl.ISA.RV64.Chain
