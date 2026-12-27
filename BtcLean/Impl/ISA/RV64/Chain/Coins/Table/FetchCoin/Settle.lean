import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCount
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCut
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.EraseNode
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.Result

/-!
# The end of `FetchCoin` for a new entry

The view below has answered. The function removes the new entry if there is no coin. Otherwise it
adds the size of the script to the memory counter of the cache.

Checked claims:

* `fetchNone`: the function removes the new entry and returns the null address.
* `fetchSome`: the function returns the new entry with the coin of the view below.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s z : CacheShape} {G G' : List (Word × Nat)} {o : OutPoint} {k : Nat}
  {cell : Word} {r u : Nat → Word} {m heap : Memory} {xs ys : List Entry} {e : Entry} {c : Coin}

set_option maxRecDepth 65536 in
/-- The function counts the bytes of the script and returns. -/
private theorem fetchCount (site : FetchSite p lib H B v coins s w under G o k cell r m)
    (held : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r u heap) (u8 : u 8 = v)
    (u21 : u 21 = cell) (slot : readLE heap (r 2 - 88#64) 8 = e.node)
    (holds : CacheHolds p H coreRV64CacheSlots B v coins z w under G' heap)
    (step : ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [stackBelow (r 2) (k + 96)] (B.cost + 7)
      m (z.ranges v ++ G') heap) (order : z.entries = xs ++ e :: ys) (key : e.key = o) :
    Leads p lib ⟨coreRV64FetchCoinBase + 184#64, u, heap⟩
      (FetchDone p H B v coins s w under G o k r m) := by
  obtain ⟨stack, taken, off⟩ := site.near
  have finish := fun q fin (now : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r q fin) =>
    fetchReturn site now
  have top := held.top
  have start := fun _ : Unit => held
  have object := holds.cache.object
  obtain ⟨takenH, offH⟩ := step.stays taken fun f mem => (off f mem).symm
  have objectOff := (offH _ (.head _)).symm
  have code' := held.setting.code .fetchCoin
  rv_run code' 104
  refine leads_pause (known := fun out => Changes [(v + 448#64, 8)] heap out) ?_ ?_
  · rv_fact
  rintro out more
  have more' : Changes [(r 2 - 4448#64, 4448), (v + 448#64, 8)] heap out := by rv_fact
  obtain ⟨holds', next⟩ := holds.counted order more' takenH stack.write
    fun f mem => (offH f mem).symm
  refine finish _ out ((start ()).after next.still (changes_copy more
    (List.forall_mem_singleton.mpr ?_)) ?_ ?_) ?_ ⟨z, G', holds', ?_, .inr ⟨e, order ▸ by simp,
      key, ?_⟩⟩
  · region
  · rv_fact
  · rv_keeps
  · rv_fact
  · exact step.trans next (List.forall_mem_singleton.mpr
      (.inl ⟨_, List.mem_append_right _ (.head _), site.nearPart⟩))
  · rv_fact

set_option maxRecDepth 65536 in
/-- The view below has a coin for the outpoint. The new entry `e` has it now. -/
theorem fetchSome (site : FetchSite p lib H B v coins s w under G o k cell r m)
    (held : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r u heap) (u8 : u 8 = v)
    (u21 : u 21 = cell) (slot : readLE heap (r 2 - 88#64) 8 = e.node)
    (holds : CacheHolds p H coreRV64CacheSlots B v coins z w under G' heap)
    (step : ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [stackBelow (r 2) (k + 96)] (B.cost + 7)
      m (z.ranges v ++ G') heap) (order : z.entries = xs ++ e :: ys) (key : e.key = o)
    (coin : e.coin = some c) (u18 : u 18 = e.node) (u10 : u 10 ≠ 0#64) :
    Leads p lib ⟨coreRV64FetchCoinBase + 154#64, u, heap⟩
      (FetchDone p H B v coins s w under G o k r m) := by
  have entry := holds.cache.entries e (order ▸ by simp)
  have own := entry.own
  have at_ := entry.coin
  unfold EntryCoin at at_
  rw [coin] at at_
  have value := at_.value
  have unspent := at_.unspent
  have top := held.top
  have code' := held.setting.code .fetchCoin
  rv_run code' 184
  rw [ite_eq_right u10]
  rv_run code' 184
  rw [ite_eq_right unspent]
  have go (q : Nat → Word) (q2 : q 2 = u 2)
      (kept : Keeps [3, 4, 8, 21, 23, 24, 25, 26, 27] q u) :
      Leads p lib ⟨coreRV64FetchCoinBase + 184#64, q, heap⟩
        (FetchDone p H B v coins s w under G o k r m) := by
    refine fetchCount site (held.after .refl (fun _ _ => rfl) q2 fun i mem => kept i ?_)
      ((kept 8 (by decide)).trans u8) ((kept 21 (by decide)).trans u21) slot holds step order key
    revert i
    decide
  rv_run code' 184
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · exact go _ (by rv_fact) (by rv_keeps)
  rv_run code' 184
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · exact go _ (by rv_fact) (by rv_keeps)
  rv_run code' 184
  exact go _ (by rv_fact) (by rv_keeps)

set_option maxRecDepth 65536 in
/-- The view below has no coin for the outpoint. The function removes the entry `e` again. -/
theorem fetchNone (site : FetchSite p lib H B v coins s w under G o k cell r m)
    (held : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r u heap) (u8 : u 8 = v)
    (u21 : u 21 = cell) (u22 : u 22 = v + 368#64) (cache : CacheAt p H v z heap)
    (below : CacheBelow p H coreRV64CacheSlots B v w under (z.ranges v) G' heap)
    (step : ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [stackBelow (r 2) (k + 96)] (B.cost + 7)
      m (z.ranges v ++ G') heap) (order : z.entries = xs ++ e :: ys) (blank : e.coin = none)
    (short : (readLE heap (e.node + 108#64) 4).toNat ≤ 28) (rest : (xs ++ ys).Perm s.entries)
    (whole : z.extra = []) (absent : ∀ d ∈ s.entries, d.key ≠ o) (none : under.lookup o = none)
    (u18 : u 18 = e.node) (u10 : u 10 = 0#64) :
    Leads p lib ⟨coreRV64FetchCoinBase + 154#64, u, heap⟩
      (FetchDone p H B v coins s w under G o k r m) := by
  obtain ⟨stack, taken, off⟩ := site.near
  obtain ⟨takenH, offH⟩ := step.stays taken fun f mem => (off f mem).symm
  have finish := fun q fin (now : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r q fin) =>
    fetchReturn site now
  have top := held.top
  have kept := held.kept
  have code' := held.setting.code .fetchCoin
  rv_run code' 232
  rv_run code'
  refine leads_known (known := fun q => q 1 = coreRV64FetchCoinBase + 240#64 ∧
    q 2 = r 2 - 96#64 ∧ q 10 = v + 368#64 ∧ q 11 = e.node ∧
    Keeps [8, 21] q u ∧ Keeps fetchSame q u) ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro q ⟨q1, q2, q10, q11, mine, same⟩
  have part : Part (r 2 - 96#64 - 192#64, 192) (r 2 - 4448#64, 4448) := by region
  have gap : ∀ f ∈ z.ranges v ++ G', Apart (r 2 - 96#64 - 192#64, 192) f := fun f mem =>
    (offH f mem).symm.mono part
  have inner : EraseNodeSite p lib H v z xs e ys cell q heap := {
    setting := held.setting
    link := by rw [q1]; decide
    stack := by rw [q2]; region
    stackTaken := by rw [q2]; exact taken_part takenH part
    cache := cache
    off := fun f mem => by rw [q2]; exact gap f (List.mem_append_left _ mem)
    order := order
    blank := blank
    short := short
    table := q10
    node := q11 }
  refine leads_handed (leads_eraseNode inner) held.setting.host.keep ?_
  rintro w' out top' kept' keeps ⟨-, cache', since⟩ frozen
  rw [q2] at top' since
  obtain ⟨below', next⟩ := below.erased cache order blank cache' since frozen gap
  have means : CacheCoins (z.erased e (xs ++ ys)) coins under :=
    site.holds.means.order rest whole
  have copy : Copy heap out (r 2 - 96#64) (r 2 - 96#64) 96 := by
    have part : Part (r 2 - 96#64, 96) (r 2 - 4448#64, 4448) := by region
    refine next.copy (taken_part takenH part) (List.forall_mem_append.mpr
      ⟨fun f mem => (offH f mem).mono_right part, List.forall_mem_singleton.mpr ?_⟩)
    region
  have frame : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r w' out :=
    held.after frozen copy (top'.trans top.symm)
      fun i mem => (kept' i (by revert i; decide)).trans (same i mem)
  have w21 := (kept' 21 (by decide)).trans ((mine 21 (by decide)).trans u21)
  have start := fun _ : Unit => frame
  have code' := frame.setting.code .fetchCoin
  rw [q1]
  rv_run code' 104
  refine finish _ out ((start ()).after .refl (fun _ _ => rfl) ?_ ?_) ?_
    ⟨_, G', ⟨below', cache', means⟩, step.trans next (List.forall_mem_singleton.mpr
      (.inl ⟨_, List.mem_append_right _ (.head _), part.trans site.nearPart⟩)), .inl ⟨?_, ?_⟩⟩
  · rv_fact
  · rv_keeps
  · rv_fact
  · rv_fact
  · rw [site.holds.means.absent absent, none]

end BtcLean.Impl.ISA.RV64.Chain
