import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCut
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheFlag
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheSet
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.EraseNode
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.SpendCoin.Move

/-!
# The end of `SpendCoin`

The function removes a fresh entry, because the view below has no coin for it. Another entry stays
as a dirty entry without a coin.

Checked claims:

* `spendReturn`: the last part of the function restores the registers.
* `spendErase`: the removal of a fresh entry.
* `spendSettle`: the write of a spent coin to another entry.
* `spendKeep`: the flags of that entry, and its place in the ring.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {k : Nat} {cell : Word} {r u : Nat → Word} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The last part of the function. -/
theorem spendReturn (site : TakeSite p lib H B v coins s w under G o c k cell r m)
    (held : FrameHeld p lib H cell 64 56 spendSaves spendSame r u heap) (u19 : u 19 = cell)
    (done : Taken p H coreRV64CacheSlots B v (coins.erase o) s w under G c (r 12)
      [stackBelow (r 2) (k + 160), (r 12, 48)] m heap) :
    Leads p lib ⟨coreRV64SpendCoinBase + 160#64, u, heap⟩
      (TakeDone p H B v coins s w under G o c k r m) := by
  obtain ⟨stack, -⟩ := site.frame
  have link := site.link
  obtain ⟨setting, u2, kept, saved, sg⟩ := held
  simp only [SavedAt, and_true] at saved
  obtain ⟨s1, s8, s9, s18, s19, s20⟩ := saved
  obtain ⟨-, -, -, guard, guardFixed, -, -⟩ := id setting.host
  have code' := setting.code .spendCoin
  rv_run code'
  rv_run code'
  have keeps : H.Keeps (s.ranges v ++ G ++ [stackBelow (r 2) (k + 160), (r 12, 48)]) m heap := by
    obtain ⟨z, G', d, -, step, -⟩ := done
    exact step.through.keeps
  exact handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) keeps ⟨by rv_fact, done⟩

/-- What the caller has after a last step that leaves the coin and the stack of the caller alone. -/
theorem TakeSite.done {z : CacheShape} {F G' S : List (Word × Nat)} {d : Word} {out : Memory}
    (site : TakeSite p lib H B v coins s w under G o c k cell r m)
    (first : ViewStep p H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 2) (k + 160), (r 12, 48)] (B.cost + 7) m (F ++ G' ++ coinBlock d c) heap)
    (moved : TempCoin p H (r 12) c d heap)
    (gap : ∀ b ∈ coinBlock d c, ∀ f ∈ F ++ G', Apart f b)
    (last : ViewStep p H (cacheRoom B v) (F ++ G') S 0 heap (z.ranges v ++ G') out)
    (part : ∀ q ∈ S, Part q (stackBelow (r 2) (k + 160)))
    (holds : CacheHolds p H coreRV64CacheSlots B v (coins.erase o) z w under G' out) :
    Taken p H coreRV64CacheSlots B v (coins.erase o) s w under G c (r 12)
      [stackBelow (r 2) (k + 160), (r 12, 48)] m out := by
  obtain ⟨-, offStack⟩ := first.stays site.stackTaken site.off
  obtain ⟨-, offObject⟩ := first.stays site.objectTaken fun f mem =>
    site.apart f (List.mem_append_left _ mem)
  refine ⟨z, G', d, holds, ?_, moved.through last.through (List.forall_mem_append.mpr
    ⟨fun f mem => offObject f (List.mem_append_left _ mem), fun q mem => ?_⟩)
      fun b mem => List.forall_mem_append.mpr ⟨gap b mem, fun q inside => ?_⟩,
    fun b mem => last.spread.apart (moved.block_taken b mem) (gap b mem)⟩
  · exact first.trans last.wider fun q mem =>
      .inl ⟨_, List.mem_append_right _ (.head _), part q mem⟩
  · exact (site.apart _ (List.mem_append_right _ (.head _))).mono (part q mem)
  · exact (offStack b (List.mem_append_right _ mem)).symm.mono (part q inside)

set_option maxRecDepth 65536 in
/-- The entry is fresh, so the function removes it. -/
theorem spendErase (site : TakeSite p lib H B v coins s w under G o c k cell r m)
    (frame : SpendFrame p lib H cell v r u heap) {z : CacheShape} {G' : List (Word × Nat)}
    {xs ys : List Entry} {e : Entry} {d : Word} (order : z.entries = xs ++ e :: ys)
    (once : (z.entries.map Entry.key).Nodup) (key : e.key = o) (u8 : u 8 = e.node)
    (means : CacheCoins z coins under) (size : readLE heap (e.node + 108#64) 4 = 0#64)
    (moved : TempCoin p H (r 12) c d heap)
    (cache : CacheAt p H v (z.renewed (xs ++ e.lend :: ys) z.ring) heap)
    (below : CacheBelow p H coreRV64CacheSlots B v w under ((z.renewed
      (xs ++ e.lend :: ys) z.ring).ranges v) G'
      heap)
    (step : ViewStep p H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 2) (k + 160), (r 12, 48)] (B.cost + 7) m
        ((z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G' ++ coinBlock d c) heap)
    (gap : ∀ b ∈ coinBlock d c, ∀ f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G',
      Apart f b) (fresh : e.fresh = true) :
    Leads p lib ⟨coreRV64SpendCoinBase + 150#64, u, heap⟩
      (TakeDone p H B v coins s w under G o c k r m) := by
  obtain ⟨held, u9, u19, u20⟩ := frame
  have top := held.top
  have kept := held.kept
  have code' := held.setting.code .spendCoin
  rv_run code'
  refine leads_known (known := fun q => q 1 = coreRV64SpendCoinBase + 160#64 ∧
    q 2 = r 2 - 64#64 ∧ q 10 = v + 368#64 ∧ q 11 = e.node ∧ q 19 = cell ∧ Keeps spendSame q u)
    ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro q ⟨q1, q2, q10, q11, q19, same⟩
  obtain ⟨takenS, offS⟩ := step.stays site.stackTaken site.off
  have deep := site.deep
  have round := site.round
  have small : Part (r 2 - 64#64 - 192#64, 192) (stackBelow (r 2) (k + 160)) :=
    below_part (a := r 2) (i := 64) (j := 192) (n := k + 160) (by omega)
  have own : Owned p.readable p.writable 16 (r 2 - 64#64 - 192#64, 192) :=
    below_owned site.stack (i := 64) (j := 192) (by omega) (by omega)
  have gapS := fun f mem => ((offS f (List.mem_append_left _ mem)).mono_right small).symm
  have inner : EraseNodeSite p lib H v (z.renewed (xs ++ e.lend :: ys) z.ring) xs e.lend ys cell
      q heap := {
    setting := held.setting
    link := by rw [q1]; decide
    stack := by rw [q2]; exact own
    stackTaken := by rw [q2]; exact taken_part takenS small
    cache := cache
    off := fun f mem => by rw [q2]; exact gapS f (List.mem_append_left _ mem)
    order := rfl
    blank := rfl
    short := by
      change (readLE heap (e.node + 108#64) 4).toNat ≤ 28
      rw [size]
      decide
    table := q10
    node := q11 }
  refine leads_handed (leads_eraseNode inner) held.setting.host.keep ?_
  rintro w' out top' kept' - ⟨-, cache', since⟩ frozen
  rw [q2] at top' since
  obtain ⟨below', next⟩ := below.erased cache rfl rfl cache' since frozen gapS
  have copy : Copy heap out (r 2 - 64#64) (r 2 - 64#64) 64 := by
    have part := site.frame.2
    refine next.copy (taken_part takenS part) (List.forall_mem_append.mpr
      ⟨fun f mem => (offS f (List.mem_append_left _ mem)).mono_right part,
        List.forall_mem_singleton.mpr ?_⟩)
    region
  have frame : FrameHeld p lib H cell 64 56 spendSaves spendSame r w' out :=
    held.after frozen copy (top'.trans top.symm)
      fun i mem => (kept' i (by revert i; decide)).trans (same i mem)
  rw [q1]
  refine spendReturn site frame ((kept' 19 (by decide)).trans q19)
    (site.done (z := (z.renewed (xs ++ e.lend :: ys) z.ring).erased e.lend (xs ++ ys)) step moved
      gap next (List.forall_mem_singleton.mpr small) ⟨below', cache',
        means.dropped once order rfl means.whole (means.fresh e (order ▸ by simp) fresh) ?_
          fun x differ => ?_⟩)
  · rw [key]
    exact Finmap.lookup_erase _ _
  · exact Finmap.lookup_erase_ne (key ▸ differ)

set_option maxRecDepth 65536 in
/-- The entry has its flags, and the function writes a spent coin to it. -/
theorem spendSettle (site : TakeSite p lib H B v coins s w under G o c k cell r m)
    {z : CacheShape} {F G' : List (Word × Nat)} {xs ys : List Entry} {e : Entry} {d : Word}
    {ring : List Word} {mid : Memory} (frame : SpendFrame p lib H cell v r u mid)
    (order : z.entries = xs ++ e :: ys) (once : (z.entries.map Entry.key).Nodup) (key : e.key = o)
    (u8 : u 8 = e.node) (u14 : u 14 = 0#64) (means : CacheCoins z coins under)
    (size : readLE mid (e.node + 108#64) 4 = 0#64) (moved : TempCoin p H (r 12) c d heap)
    (first : ViewStep p H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 2) (k + 160), (r 12, 48)] (B.cost + 7) m (F ++ G' ++ coinBlock d c) heap)
    (gap : ∀ b ∈ coinBlock d c, ∀ f ∈ F ++ G', Apart f b)
    (cache : CacheAt p H v (z.renewed (xs ++ e.lend.flagged true false :: ys) ring) mid)
    (below : CacheBelow p H coreRV64CacheSlots B v w under
      ((z.renewed (xs ++ e.lend.flagged true false :: ys) ring).ranges v) G' mid)
    (step : ViewStep p H (cacheRoom B v) (F ++ G') [] 0 heap
      ((z.renewed (xs ++ e.lend.flagged true false :: ys) ring).ranges v ++ G') mid) :
    Leads p lib ⟨coreRV64SpendCoinBase + 242#64, u, mid⟩
      (TakeDone p H B v coins s w under G o c k r m) := by
  obtain ⟨held, u9, u19, u20⟩ := frame
  have top := held.top
  have kept := held.kept
  have own := (cache.entries (e.lend.flagged true false) (by simp [CacheShape.renewed])).own
  change Owned p.readable p.writable 8 (e.node, 120) at own
  have code' := held.setting.code .spendCoin
  rv_run code' 160
  rv_run code' 160
  rv_run code' 160
  refine leads_known (known := fun q => q 2 = r 2 - 64#64 ∧ q 19 = cell ∧ Keeps spendSame q u)
    ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
  rintro q ⟨q2, q19, same⟩
  refine leads_pause (known := fun out =>
    Changes [(e.node + 72#64, 8), (e.node + 112#64, 4)] mid out ∧
    readLE out (e.node + 72#64) 8 = spentValue ∧ readLE out (e.node + 108#64) 4 = 0#64) ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
  rintro out ⟨changes, value, none⟩
  have cache' := cache.settled rfl rfl changes value none
  obtain ⟨below', next⟩ := below.touched cache rfl cache' rfl changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨.inl (part_slice (o := 72) (by omega)), .inl (part_slice (o := 112) (by omega))⟩)
  obtain ⟨takenS, offS⟩ := first.stays site.stackTaken site.off
  obtain ⟨takenM, offM⟩ := step.stays takenS fun f mem => offS f (List.mem_append_left _ mem)
  have copy : Copy mid out (r 2 - 64#64) (r 2 - 64#64) 64 := by
    have part := site.frame.2
    exact next.copy (taken_part takenM part) fun f mem => (offM f (by simpa using mem)).mono_right
      part
  refine spendReturn site (held.after next.still copy (q2.trans top.symm) same) q19
    (site.done (z := (z.renewed (xs ++ e.lend.flagged true false :: ys) ring).renewed
      (xs ++ { e.lend.flagged true false with lent := false } :: ys) ring) first moved gap
      (step.trans next (by simp)) (by simp) ⟨below', cache',
        means.renewed once order rfl means.whole rfl rfl rfl (by simp) ?_ fun x differ => ?_⟩)
  · rw [key]
    exact Finmap.lookup_erase _ _
  · exact Finmap.lookup_erase_ne (key ▸ differ)

set_option maxRecDepth 65536 in
/-- The entry is not fresh, so it stays in the cache as a dirty entry. -/
theorem spendKeep (site : TakeSite p lib H B v coins s w under G o c k cell r m)
    (frame : SpendFrame p lib H cell v r u heap) {z : CacheShape} {G' : List (Word × Nat)}
    {xs ys : List Entry} {e : Entry} {d : Word} (order : z.entries = xs ++ e :: ys)
    (once : (z.entries.map Entry.key).Nodup) (key : e.key = o) (u8 : u 8 = e.node)
    (u15 : u 15 = e.flags) (means : CacheCoins z coins under)
    (size : readLE heap (e.node + 108#64) 4 = 0#64)
    (moved : TempCoin p H (r 12) c d heap)
    (cache : CacheAt p H v (z.renewed (xs ++ e.lend :: ys) z.ring) heap)
    (below : CacheBelow p H coreRV64CacheSlots B v w under ((z.renewed
      (xs ++ e.lend :: ys) z.ring).ranges v) G'
      heap)
    (step : ViewStep p H (cacheRoom B v) (s.ranges v ++ G)
      [stackBelow (r 2) (k + 160), (r 12, 48)] (B.cost + 7) m
        ((z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G' ++ coinBlock d c) heap)
    (gap : ∀ b ∈ coinBlock d c, ∀ f ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).ranges v ++ G',
      Apart f b) (fresh : e.fresh = false) :
    Leads p lib ⟨coreRV64SpendCoinBase + 202#64, u, heap⟩
      (TakeDone p H B v coins s w under G o c k r m) := by
  obtain ⟨takenS, offS⟩ := step.stays site.stackTaken site.off
  have part := site.frame.2
  have at_ : e.lend ∈ (z.renewed (xs ++ e.lend :: ys) z.ring).entries := by
    simp [CacheShape.renewed]
  have go (T : List (Word × Nat)) (ring : List Word) (q : Nat → Word) (mid : Memory)
      (changes : Changes T heap mid)
      (touch : ∀ q ∈ T, TouchRange v (z.renewed (xs ++ e.lend :: ys) z.ring) e.lend q)
      (cache' : CacheAt p H v (z.renewed (xs ++ e.lend.flagged true false :: ys) ring) mid)
      (size' : readLE mid (e.node + 108#64) 4 = 0#64) (q2 : q 2 = u 2) (q14 : q 14 = 0#64)
      (same : Keeps [3, 4, 8, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27] q u) :
      Leads p lib ⟨coreRV64SpendCoinBase + 242#64, q, mid⟩
        (TakeDone p H B v coins s w under G o c k r m) := by
    obtain ⟨below', next⟩ := below.touched cache rfl cache' rfl changes touch
    have copy : Copy heap mid (r 2 - 64#64) (r 2 - 64#64) 64 :=
      next.copy (taken_part takenS part) fun f mem =>
        (offS f (List.mem_append_left _ (by simpa using mem))).mono_right part
    exact spendSettle site ⟨frame.held.after next.still copy q2
      fun i mem => same i (by revert i; decide), (same 9 (by decide)).trans frame.u9,
      (same 19 (by decide)).trans frame.u19, (same 20 (by decide)).trans frame.u20⟩ order once key
      ((same 8 (by decide)).trans u8) q14 means size' moved step gap cache' below' next
  have entry := cache.entries e.lend at_
  have own := entry.own
  change Owned p.readable p.writable 8 (e.node, 120) at own
  have object := cache.object
  have flags : readLE heap (e.node + 64#64) 1 = e.flags := entry.flags
  have u20 := frame.u20
  have code' := frame.held.setting.code .spendCoin
  have fits : e.flags = if e.dirty then 1#64 else 0#64 := by simp [Entry.flags, fresh]
  have away := cache.node_object at_
  change Apart (v, 456) (e.node, 120) at away
  cases dirty : e.dirty with
  | true =>
    rw [fits, dirty] at u15 flags
    change _ = 1#64 at u15 flags
    have set (out : Memory) := cache.reflagged (dirty := true) (fresh := false) (heap := out) rfl
      (.inl dirty) (.inl rfl)
    clear cache below step entry means frame moved
    rv_run code' 242
    rv_run code' 242
    refine go [(e.node + 64#64, 1)] z.ring _ _ ?_ ?_ (set _ ?_ ?_) ?_ ?_ ?_ ?_
    · rv_fact
    · exact List.forall_mem_singleton.mpr (.inl (part_slice (o := 64) (by omega)))
    · rv_fact
    · change _ = 1#64
      rv_fact
      rfl
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_keeps
  | false =>
    rw [fits, dirty] at u15 flags
    change _ = 0#64 at u15 flags
    have set (out : Memory) := cache.flagged (dirty := true) (fresh := false) (heap := out) rfl
      ⟨dirty, fresh⟩ (.inl rfl)
    have facts := cache.tail rfl ⟨dirty, fresh⟩
    have touch : TouchRange v (z.renewed (xs ++ e.lend :: ys) z.ring) e.lend
        (z.ring.getLastD (v + 256#64) + 48#64, 8) :=
      .inr ⟨_, CacheShape.tail_mem z v, by region⟩
    dsimp only [CacheShape.renewed] at set facts
    revert set facts touch
    generalize z.ring.getLastD (v + 256#64) = tail
    rintro set ⟨low, ownT, gapT, gapV⟩ touch
    clear cache below step entry means frame moved
    rv_run code' 242
    rv_run code' 242
    refine go [(e.node + 64#64, 1), (e.node + 48#64, 16), (v + 296#64, 8), (tail + 48#64, 8)]
      (z.ring ++ [e.node + 8#64]) _ _ ?_ ?_ (set _ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_
    · rv_fact
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨.inl (part_slice (o := 64) (by omega)), .inl (part_slice (o := 48) (by omega)),
        .inr ⟨_, .head _, by region⟩, touch⟩
    · rv_fact
    · change _ = 1#64
      rv_fact
      rfl
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
