import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCoins
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCount
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCut
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheTable
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.EraseNode
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Return

/-!
# The end of `FetchCoin` on x86-64

The view below has answered. With a coin, the function counts the memory of the script and returns
the new entry. Without a coin, it removes the entry again and returns the null address.

Checked claims:

* `fetchSome`: the function returns the entry with the coin.
* `fetchNone`: the function removes the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheBelow CacheCoins CacheHolds CacheShape CoinBase
  Entry EntryCoin Fetched Since ViewStep below_head cacheRoom cacheRoom_step changes_copy
  changes_frozen copy_slice copy_trans part_slice spentValue stackBelow taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs : Word} {coins under : UtxoSet} {s z : CacheShape} {G G' : List (Word × Nat)}
  {o : OutPoint} {k : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}
  {xs ys : List Entry} {e : Entry} {c : Coin}

set_option maxRecDepth 65536 in
/-- The function counts the bytes of the script and returns. -/
private theorem fetchCount (site : FetchSite p lib H B v coins s w under G o k fs r m)
    (frame : FetchFrame p lib H fs r u m heap) (u3 : u 3 = v) (u5 : u 5 = e.node)
    (holds : CacheHolds (user p) H coreAMD64CacheSlots B v coins z w under G' heap)
    (step : ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 4) (k + 112)] (B.cost + 7) m (z.ranges v ++ G') heap)
    (order : z.entries = xs ++ e :: ys) (key : e.key = o) :
    Leads p lib ⟨coreAMD64FetchCoinBase + 258#64, u, g, heap, fs⟩
      (FetchDone p H B v coins s w under G o k fs r f m) := by
  obtain ⟨stack, taken, off⟩ := site.near
  have object : Owned (reads p) (writes p) 8 (v, 456) := holds.cache.object
  obtain ⟨takenH, offH⟩ := step.stays taken fun f mem => (off f mem)
  have objectOff := offH _ (.head _)
  have entry := holds.cache.entries e (order ▸ by simp)
  have own : Owned (reads p) (writes p) 8 (e.node, 120) := entry.own
  have code' := frame.setting.code .fetchCoin
  have finish : ∀ (q : Nat → Word) (g : Flags) (fin : Memory),
      FetchFrame p lib H fs r q m fin → q 5 = e.node →
      Changes [(v + 448#64, 8)] heap fin →
      Leads p lib ⟨coreAMD64FetchCoinBase + 120#64, q, g, fin, fs⟩
        (FetchDone p H B v coins s w under G o k fs r f m) := by
    intro q g fin now q5 more
    have more' : Changes [(r 4 - 4472#64, 4472), (v + 448#64, 8)] heap fin :=
      more.parts (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩)
    obtain ⟨holds', next⟩ := holds.counted order more'
      (taken_part takenH (.head (show 4472 ≤ 4480 by omega))) stack.write
      fun f mem => (offH f mem).symm.mono (.head (by omega))
    refine fetchDone site now q5 ⟨z, G', holds', step.trans next (List.forall_mem_singleton.mpr
      (.inl ⟨_, List.mem_append_right _ (.head _), below_head (by have := site.deep; omega)⟩)),
      .inr ⟨e, order ▸ by simp, key, rfl⟩⟩
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4472#64, 4480) := by region
  have slot : Part (v + 448#64, 8) (v, 456) := part_slice (o := 448) (by omega)
  have apart : Apart (v + 448#64, 8) (r 4 - 64#64, 72) :=
    (objectOff.mono_right saved).mono slot
  have u4 := frame.u4
  have go : ∀ (q : Nat → Word) (g : Flags), q 3 = v → q 5 = e.node → q 4 = u 4 → Forward q →
      Leads p lib ⟨coreAMD64FetchCoinBase + 284#64, q, g, heap, fs⟩
        (FetchDone p H B v coins s w under G o k fs r f m) := by
    intro q g q3 q5 q4 df
    have q4' : q 4 = r 4 - 104#64 := q4.trans u4
    have now : FetchFrame p lib H fs r q m heap := frame.after .refl (fun _ _ => rfl) df q4
    have code' := now.setting.code .fetchCoin
    x_run code' 120
    refine finish _ _ _ (now.after ?still ?copy ?df ?top) (by x_fact) ?changes
    case changes => region
    case still =>
      refine changes_frozen (p := user p) (rs := [(v + 448#64, 8)]) (by region) ?_
      simpa using object.write.field 448 8 (by omega)
    case copy =>
      refine changes_copy (rs := [(v + 448#64, 8)]) (by region) ?_
      exact List.forall_mem_singleton.mpr apart
    case df => x_fact
    case top => x_fact
  have keep : ∀ (q : Nat → Word) (i : Nat) (x : Word), i ≠ 48 → Forward q →
      Forward (put q i x) := fun q i x other df => by
    simpa only [Forward, put, ite_eq_right (Ne.symm other)] using df
  have df := frame.df
  x_run code' 284 120
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · exact go _ _ (by x_fact) (by x_fact) (by x_fact) (keep _ _ _ (by decide) df)
  x_run code' 284
  refine go _ _ (by x_fact) (by x_fact) (by x_fact) ?_
  repeat' apply keep _ _ _ (by decide)
  exact df

set_option maxRecDepth 65536 in
/-- The view below has a coin for the outpoint. The new entry `e` has it now. -/
theorem fetchSome (site : FetchSite p lib H B v coins s w under G o k fs r m)
    (frame : FetchFrame p lib H fs r u m heap) (u3 : u 3 = v) (u5 : u 5 = e.node)
    (holds : CacheHolds (user p) H coreAMD64CacheSlots B v coins z w under G' heap)
    (step : ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 4) (k + 112)] (B.cost + 7) m (z.ranges v ++ G') heap)
    (order : z.entries = xs ++ e :: ys) (key : e.key = o) (coin : e.coin = some c)
    (answer : (u 0).setWidth 8 ≠ 0#8) :
    Leads p lib ⟨coreAMD64FetchCoinBase + 247#64, u, g, heap, fs⟩
      (FetchDone p H B v coins s w under G o k fs r f m) := by
  have entry := holds.cache.entries e (order ▸ by simp)
  have own : Owned (reads p) (writes p) 8 (e.node, 120) := entry.own
  have at_ := entry.coin
  unfold EntryCoin at at_
  rw [coin] at at_
  have value : readLE heap (e.node + 72#64) 8 = c.output.value.toBitVec := at_.value
  have unspent : c.output.value.toBitVec ≠ -1#64 := at_.unspent
  have code' := frame.setting.code .fetchCoin
  x_run code' 258
  rw [ite_eq_right answer]
  x_run code' 258
  rw [ite_eq_right (show c.output.value.toBitVec ≠ 18446744073709551615#64 from unspent)]
  exact fetchCount site frame u3 u5 holds step order key

set_option maxRecDepth 65536 in
/-- The view below has no coin for the outpoint. The function removes the entry `e` again. -/
theorem fetchNone (site : FetchSite p lib H B v coins s w under G o k fs r m)
    (frame : FetchFrame p lib H fs r u m heap) (u5 : u 5 = e.node) (u14 : u 14 = v + 368#64)
    (cache : CacheAt (user p) H v z heap)
    (below : CacheBelow (user p) H coreAMD64CacheSlots B v w under (z.ranges v) G' heap)
    (step : ViewStep (user p) H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 4) (k + 112)] (B.cost + 7) m (z.ranges v ++ G') heap)
    (order : z.entries = xs ++ e :: ys) (blank : e.coin = none)
    (short : (readLE heap (e.node + 108#64) 4).toNat ≤ 28) (rest : (xs ++ ys).Perm s.entries)
    (whole : z.extra = []) (absent : ∀ d ∈ s.entries, d.key ≠ o) (none : under.lookup o = none)
    (answer : (u 0).setWidth 8 = 0#8) :
    Leads p lib ⟨coreAMD64FetchCoinBase + 247#64, u, g, heap, fs⟩
      (FetchDone p H B v coins s w under G o k fs r f m) := by
  obtain ⟨stack, taken, off⟩ := site.near
  obtain ⟨takenH, offH⟩ := step.stays taken fun f mem => (off f mem)
  have u4 := frame.u4
  have df := frame.df
  have host := frame.setting.host
  have top := site.top
  have code' := frame.setting.code .fetchCoin
  x_run code' 304
  rw [ite_eq_left answer]
  x_run code'
  have push : Changes [(r 4 - 112#64, 8)] heap
      (storeLE 8 heap (r 4 + 18446744073709551504#64) 6951291#64) := by region
  have ret : readLE (storeLE 8 heap (r 4 + 18446744073709551504#64) 6951291#64)
      (r 4 - 112#64) 8 = 6951291#64 := by x_fact
  generalize storeLE 8 heap (r 4 + 18446744073709551504#64) 6951291#64 = mid at push ret ⊢
  rw [show r 4 + 18446744073709551504#64 = r 4 - 112#64 by bv_omega]
  have slotPart : Part (r 4 - 112#64, 8) (r 4 - 4472#64, 4480) := by region
  have still : Frozen (user p) heap mid := changes_frozen (p := user p) push
    (by simpa using by region)
  have own : H.Owned heap (r 4 - 112#64) 8 := taken_part takenH slotPart
  have gap : ∀ f ∈ z.ranges v ++ G', Apart (r 4 - 112#64, 8) f := fun f mem =>
    (offH f mem).symm.mono slotPart
  obtain ⟨cacheMid, belowMid, pushed⟩ := below.beside cache push own
    (show RV64.Span (writes p) (r 4 - 112#64) 8 by
      have := site.near.1.write
      region) gap
  have part : Part (r 4 - 112#64 - 120#64, 128) (r 4 - 4472#64, 4480) := by
    rw [show r 4 - 112#64 - 120#64 = r 4 - 232#64 by bv_omega]
    region
  have zone : Part (r 4 - 112#64 - 120#64, 120) (r 4 - 4472#64, 4480) :=
    (show Part (r 4 - 112#64 - 120#64, 120) (r 4 - 112#64 - 120#64, 128) from
      .head (by omega)).trans part
  have takenMid := (Since.changes (H := H) push
    (List.forall_mem_singleton.mpr own)).plain.owned (F := []) takenH (by simp)
  have inner : EraseNodeSite p lib H v z xs e ys fs
      (put (put (put u 7 (v + 368#64)) 6 e.node) 4 (r 4 - 112#64)) mid := by
    refine ⟨frame.setting.frozen still, ?link, ?df, ?stack, ?top, ?stackTaken, cacheMid, ?off,
      order, blank, ?short, ?table, ?node⟩
    all_goals try simp only [↓readPut]
    case link =>
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df => x_fact
    case stack =>
      rw [show r 4 - 112#64 - 120#64 = r 4 - 232#64 by bv_omega]
      region
    case top => region
    case stackTaken => exact taken_part takenMid part
    case off =>
      intro f mem
      exact (offH f (List.mem_append_left _ mem)).symm.mono part
    case short =>
      have entry := cache.entries e (order ▸ by simp)
      have own : Owned (reads p) (writes p) 8 (e.node, 120) := entry.own
      have size : Part (e.node + 108#64, 4) (e.node, 120) := by region
      have away : Apart (r 4 - 112#64, 8) (e.node + 108#64, 4) := by
        obtain ⟨g, inside, part⟩ := cache.cell_inside (CacheShape.range_mem
          (order ▸ by simp : e ∈ z.entries))
        exact (gap g (List.mem_append_left _ inside)).mono_right (size.trans part)
      rw [read_copied (changes_copy push (List.forall_mem_singleton.mpr away))]
      exact short
  refine leads_handed (leads_eraseNode inner) host.keep ?_
  intro q g1 out top1 kept df1 keeps result same1
  obtain ⟨-, cache', since⟩ := result
  simp only [↓readPut] at top1 since ⊢
  rw [ret]
  obtain ⟨below', next⟩ := belowMid.erased cacheMid order blank cache' since same1
    (q := (r 4 - 112#64 - 120#64, 120)) fun f mem => (offH f mem).symm.mono zone
  have means : CacheCoins (z.erased e (xs ++ ys)) coins under :=
    site.holds.means.order rest whole
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4472#64, 4480) := by region
  have kept1 : Copy heap mid (r 4 - 64#64) (r 4 - 64#64) 72 :=
    changes_copy push (List.forall_mem_singleton.mpr (by region))
  have kept2 : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine next.copy (taken_part takenMid saved) (List.forall_mem_append.mpr
      ⟨fun f mem => (offH f mem).mono_right saved, List.forall_mem_singleton.mpr ?_⟩)
    rw [show r 4 - 112#64 - 120#64 = r 4 - 232#64 by bv_omega]
    region
  have q4 : q 4 = r 4 - 104#64 := by rw [top1]; bv_omega
  have after : FetchFrame p lib H fs r q m out :=
    frame.after (still.trans same1) (copy_trans kept2 kept1) df1 (q4.trans u4.symm)
  have code2 := after.setting.code .fetchCoin
  x_run code2 123
  have done : Fetched (user p) H coreAMD64CacheSlots B v coins s w under G o
      (stackBelow (r 4) (k + 112)) m 0#64 out := by
    have deep := site.deep
    have near : Part (r 4 - 4472#64, 4472) (stackBelow (r 4) (k + 112)) :=
      below_head (a := r 4) (j := 4472) (by omega)
    have first := step.trans pushed (List.forall_mem_singleton.mpr (.inl ⟨_,
      List.mem_append_right _ (.head _),
      (show Part (r 4 - 112#64, 8) (r 4 - 4472#64, 4472) by region).trans near⟩))
    have whole := first.trans next (List.forall_mem_singleton.mpr (.inl ⟨_,
      List.mem_append_right _ (.head _),
      (show Part (r 4 - 112#64 - 120#64, 120) (r 4 - 4472#64, 4472) by
        rw [show r 4 - 112#64 - 120#64 = r 4 - 232#64 by bv_omega]
        region).trans near⟩))
    exact ⟨_, G', ⟨below', cache', means⟩, whole, .inl ⟨rfl, by
      rw [site.holds.means.absent absent, none]⟩⟩
  refine fetchReturn site (u := ?regs) ?again ?value done
  case again => exact after.after .refl (fun _ _ => rfl) (by x_fact) (by x_fact)
  case value => x_fact

end BtcLean.Impl.ISA.X86.Chain
