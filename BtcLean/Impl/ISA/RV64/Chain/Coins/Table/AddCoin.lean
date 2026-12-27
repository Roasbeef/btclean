import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Return

/-!
# `AddCoin` of Core's coin cache

`CCoinsViewCache::AddCoin` moves a coin of the caller into the cache. It leaves out a coin with an
unspendable script. The cache is on top of any view.

Checked claims:

* `leads_storeCoin`: after the call the cache stands for the coins with the new one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {d cell : Word} {r u : Nat → Word} {m heap : Memory} {pc : Word}

set_option maxRecDepth 65536 in
/-- The test of `possible_overwrite` after the search and the move of the coin. The compiler has
made two copies of this test. -/
private theorem storeWay (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (spend : c.isSpendable = true)
    (now : StoreReady p lib H B cell v coins s w under G o r m u heap)
    (at_ : pc = coreRV64AddCoinBase + 220#64 ∨ pc = coreRV64AddCoinBase + 544#64) :
    Leads p lib ⟨pc, u, heap⟩ (Reached (coreRV64AddCoinBase + 310#64)
      (StoreMoved p lib H B cell v coins s w under G o c d r m)) := by
  have code' := now.1.held.setting.code .addCoin
  have u22 := now.1.u22
  by_cases zero : r 13 = 0#64
  · have next := storeNew site now ((site.fresh spend).resolve_left fun no => no zero)
    rw [zero] at u22
    clear now
    rcases at_ with rfl | rfl <;> rv_run code' 224 <;> exact next
  · have next := storeOver site now
    clear now
    rcases at_ with rfl | rfl
    · rv_run code' 224 548
      rw [ite_eq_right zero]
      exact next
    · rv_run code' 224 548
      rw [ite_eq_right zero]
      exact next

/-- `AddCoin` for the cache at `v`, the outpoint `o` and the coin `c`. -/
theorem leads_storeCoin (site : StoreSite p lib H B v coins s w under G o c d cell r m) :
    Leads p lib ⟨coreRV64AddCoinBase, r, m⟩ (StoreDone p H B v coins s w under G o c d r m) := by
  refine (storeStart site).bind fun t hold => ?_
  obtain ⟨_, u, heap⟩ := t
  rcases hold with ⟨spend, at_, opened⟩ | ⟨spend, at_, opened⟩ <;> dsimp only at at_ opened <;>
    subst at_
  · have ready : Leads p lib ⟨coreRV64AddCoinBase + 80#64, u, heap⟩ fun t =>
        (t.pc = coreRV64AddCoinBase + 220#64 ∨ t.pc = coreRV64AddCoinBase + 544#64) ∧
          StoreReady p lib H B cell v coins s w under G o r m t.regs t.mem := by
      refine (storeNode site opened).bind fun t hold => ?_
      obtain ⟨at_, node⟩ := hold
      obtain ⟨_, u, heap⟩ := t
      dsimp only at at_ node
      subst at_
      refine (storeSize site node).bind fun t hold => ?_
      obtain ⟨at_, look⟩ := hold
      obtain ⟨_, w, mid⟩ := t
      dsimp only at at_ look
      subst at_
      refine (storeFind site look).bind fun t hold => ?_
      obtain ⟨_, q, out⟩ := t
      rcases hold with ⟨at_, found⟩ | ⟨at_, missing⟩ <;> dsimp only at at_ <;> subst at_
      · exact (storeReturned site found).mono fun t hold => ⟨.inl hold.1, hold.2⟩
      · exact (storeInsert site missing).mono fun t hold => ⟨.inr hold.1, hold.2⟩
    refine ready.bind fun t hold => (storeWay site spend hold.2 hold.1).bind fun t hold => ?_
    obtain ⟨at_, moved⟩ := hold
    obtain ⟨_, w, mid⟩ := t
    dsimp only at at_ moved
    subst at_
    refine (storeMark site moved).bind fun t hold => ?_
    obtain ⟨at_, marked⟩ := hold
    obtain ⟨_, q, out⟩ := t
    dsimp only at at_ marked
    subst at_
    refine (storeCount site marked).bind fun t hold => ?_
    obtain ⟨at_, marked⟩ := hold
    obtain ⟨_, q, out⟩ := t
    dsimp only at at_ marked
    subst at_
    exact storeReturn site marked.1 (marked.back spend)
  · exact storeReturn site opened.1 (site.unchanged spend opened.2)

end BtcLean.Impl.ISA.RV64.Chain
