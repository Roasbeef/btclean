import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheTable
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Ask
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Look

/-!
# `FetchCoin` of a coin cache of Core on x86-64

The function returns the entry of the cache for an outpoint. If the cache has no entry, it asks
the view below and keeps the coin that it gets.

Checked claims:

* `leads_fetchCoin`: the cache stands for the same set as before. RAX holds the address of the
  entry for the outpoint, or the null address if the set has no coin for it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape CoinBase Entry below_head cacheRoom cacheRoom_less
  frontOf stackBelow)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint}
  {k : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The cache has an entry for the outpoint. -/
private theorem fetchFound (site : FetchSite p lib H B v coins s w under G o k fs r m)
    (opened : FetchOpened p lib H v s o fs r u m heap)
    (changes : Changes [(r 4 - 4472#64, 4472)] m heap) {xs ys : List Entry} {e : Entry}
    (order : s.entries = xs ++ e :: ys) (key : e.key = o) (u0 : u 0 = frontOf v xs) :
    Leads p lib ⟨coreAMD64FetchCoinBase + 101#64, u, g, heap, fs⟩
      (FetchDone p H B v coins s w under G o k fs r f m) := by
  obtain ⟨stack, taken, off⟩ := site.near
  have holds := (site.holds.quiet changes (RV64.Chain.taken_part taken (.head (by omega)))
    stack.write fun g mem => (off g mem).symm.mono (.head (by omega))).1
  have step := (site.holds.quiet changes (RV64.Chain.taken_part taken (.head (by omega)))
    stack.write fun g mem => (off g mem).symm.mono (.head (by omega))).2
  have cache := holds.cache
  have mem : e ∈ s.entries := order ▸ by simp
  have own : Owned (reads p) (writes p) 8 (e.node, 120) := (cache.entries e mem).own
  have link : readLE heap (frontOf v xs) 8 = e.node := (cache.next order).1
  obtain ⟨front, -, -⟩ := cache.front order
  have front : Owned (reads p) (writes p) 8 (frontOf v xs, 8) := front
  have host := opened.setting.host
  have first := host.live (a := frontOf v xs) (by have := front.toShown; region)
  have some := host.live (a := e.node) (by have := own.toShown; region)
  have code' := opened.setting.code .fetchCoin
  x_run code' 120
  rw [ite_eq_right first]
  x_run code' 120
  rw [ite_eq_right some]
  x_run code' 120
  have widened := (step.less (fun _ _ => cacheRoom_less) (show 0 ≤ B.cost + 7 by omega)).parts
    (T := [stackBelow (r 4) (k + 112)])
    (List.forall_mem_singleton.mpr ⟨_, .head _, below_head (a := r 4) (j := 4472)
      (by have := site.deep; omega)⟩)
  have frame : FetchFrame p lib H fs r (put (put u 5 e.node) 0 0#64) m heap :=
    opened.toFetchFrame.after .refl (fun _ _ => rfl)
      (by have := opened.df; simpa only [Forward, put, ite_eq_right (by decide : ¬(48 : Nat) = 0),
        ite_eq_right (by decide : ¬(48 : Nat) = 5)] using this) (by x_fact)
  exact fetchDone site frame (a := e.node) (by x_fact)
    ⟨s, G, holds, widened, .inr ⟨e, mem, key, rfl⟩⟩

/-- The call of `FetchCoin`. The view below gets `k` bytes of stack. -/
theorem leads_fetchCoin (gets : GetsCoins B k lib fs m)
    (site : FetchSite p lib H B v coins s w under G o k fs r m) :
    Leads p lib ⟨coreAMD64FetchCoinBase, r, f, m, fs⟩
      (FetchDone p H B v coins s w under G o k fs r f m) := by
  refine (fetchLook (f := f) site).bind fun t hold => ?_
  obtain ⟨at_, fsb, opened, result, changes⟩ := hold
  obtain ⟨_, u, g, heap, seg⟩ := t
  change seg = fs at fsb
  subst at_ fsb
  rcases result with ⟨zero, absent⟩ | ⟨xs, e, ys, order, key, front⟩
  · refine (fetchNode site opened changes zero).bind fun t hold => ?_
    obtain ⟨at_, fsb, node⟩ := hold
    obtain ⟨_, q, g', mid, seg'⟩ := t
    change seg' = seg at fsb
    subst at_ fsb
    refine (fetchInsert site absent node).bind fun t hold => ?_
    obtain ⟨at_, fsb, added⟩ := hold
    obtain ⟨_, q', g'', out, seg''⟩ := t
    change seg'' = seg' at fsb
    subst at_ fsb
    exact fetchAsk gets site absent added
  · exact fetchFound site opened changes order key front

end BtcLean.Impl.ISA.X86.Chain
