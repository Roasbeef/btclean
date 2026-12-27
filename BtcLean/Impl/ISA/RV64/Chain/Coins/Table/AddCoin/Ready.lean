import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Entry
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Find

/-!
# The entry of `AddCoin`

After the lookup the function has the entry of the outpoint. It is an entry that the cache had, or
the new one.

Checked claims:

* `storeReturned`: the function puts the new node back when the cache has an entry.
* `storeInsert`: the function adds the new entry to the table.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w x : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {d cell : Word} {r u : Nat → Word} {m heap : Memory}

/-- The address of the entry is in S0. -/
def StoreReady (p : Permissions) (lib : Library) (H : Heap (Data p)) (B : CoinBase p H)
    (cell v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat)) (o : OutPoint) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop :=
  StoreFrame p lib H cell v r u heap ∧ ∃ z xs e ys, u 8 = e.node ∧
    StoreEntry p H coreRV64CacheSlots B v coins s w under G o (r 2 - 4480#64, 4480) m z xs e ys heap

set_option maxRecDepth 65536 in
/-- The cache has an entry, so the new node goes back to the pool. -/
theorem storeReturned (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreFound p lib H cell v s o r m x u heap) :
    Leads p lib ⟨coreRV64AddCoinBase + 154#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 220#64)
      (StoreReady p lib H B cell v coins s w under G o r m)) := by
  obtain ⟨node, u19, xs, e, ys, order, key, u8⟩ := now
  have offS := node.cellOff site
  obtain ⟨⟨held, u9, u18, u20, u22, u23⟩, free, rest, links, chunks, cache, entry, step, low⟩ :=
    node
  obtain ⟨takenH, offH⟩ := step.stays site.stackTaken fun f mem =>
    (site.off f (List.mem_append_left _ mem)).symm
  have at_ : e ∈ (s.allocated x free rest links chunks).entries := by
    change e ∈ s.entries
    exact order ▸ by simp
  have ownE : Owned p.readable p.writable 8 (e.node, 120) := (cache.entries e at_).own
  have ownX : Owned p.readable p.writable 8 (x, 120) := entry.own
  have flags : readLE heap (x + 64#64) 1 = 0#64 := entry.flags
  have empty : readLE heap (x + 108#64) 4 = 0#64 := by
    have spent := entry.coin
    have := (spent.resolve_left (by simp)).size
    rwa [BitVec.add_assoc] at this
  have pool : readLE heap (v + 384#64) 8 = s.pool := cache.pool
  have object := cache.object
  have ownP : Owned p.readable p.writable 8 (s.pool, 200) := cache.pooled.object
  have offE : Apart (x, 120) (e.node, 120) :=
    cache.lone_apart (List.mem_append_right _ (.head _)) at_
  have offP : Apart (v + 256#64, 200) (s.pool, 200) := cache.pool_off _ (.head _)
  have lone : (x, 120) ∈ (s.allocated x free rest links chunks).cells :=
    CacheShape.lone_cell (List.mem_append_right _ (.head _))
  have offPX : Apart (s.pool, 200) (x, 120) := ((cache.pooled.idle (.head _)).2.1 _ lone).symm
  have offPE : Apart (s.pool, 200) (e.node, 120) :=
    ((cache.pooled.idle (.head _)).2.1 _ (CacheShape.entry_cell at_)).symm
  have offVX : Apart (v, 456) (x, 120) :=
    cache.cell_off (CacheShape.cell_mem lone)
  have offVE : Apart (v, 456) (e.node, 120) := cache.node_object at_
  have offSV : Apart (v, 456) (r 2 - 4480#64, 4480) := offH _ (.head _)
  have offSP : Apart (s.pool, 200) (r 2 - 4480#64, 4480) := offSV.mono cache.pool_part
  have finish (mid out : Memory) (q : Nat → Word)
      (one : Changes [(x, 8), headOf s.pool 15] heap mid)
      (link : readLE mid x 8 = readLE heap (headOf s.pool 15).1 8)
      (head : readLE mid (headOf s.pool 15).1 8 = x)
      (count : Changes [(v + 448#64, 8)] mid out)
      (kept : Keeps [2, 3, 4, 8, 9, 18, 20, 22, 23, 27] q u) :
      Reached (coreRV64AddCoinBase + 220#64) (StoreReady p lib H B cell v coins s w under G o r m)
        ⟨coreRV64AddCoinBase + 220#64, q, out⟩ := by
    have ready := site.holds.returned cache step low (fun g mem =>
      site.off g (List.mem_append_right _ mem)) order key one link head count
    have all : Changes [(x, 8), headOf s.pool 15, (v + 448#64, 8)] heap out :=
      (one.mono (by simp)).trans (count.mono (by simp))
    have still : Frozen p heap out := by
      refine changes_frozen all ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨by region, by region, by region⟩
    have copy : Copy heap out (r 2 - 128#64) (r 2 - 128#64) 128 := by
      refine changes_copy all ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨by region, by region, by region⟩
    exact ⟨rfl, ⟨held.after still copy (kept 2 (by decide)) fun i mem => kept i (by
      revert i; decide), (kept 9 (by decide)).trans u9, (kept 18 (by decide)).trans u18,
      (kept 20 (by decide)).trans u20, (kept 22 (by decide)).trans u22,
      (kept 23 (by decide)).trans u23⟩, _, xs, e, ys, (kept 8 (by decide)).trans u8, ready⟩
  have code' := held.setting.code .addCoin
  have setting := held.setting
  have start := fun (out : Memory) (still : Frozen p heap out) => setting.frozen still
  clear setting
  clear cache entry step low held at_ lone offH offS takenH
  rv_run code' 206
  rv_run code' 206
  rv_run code' 206
  refine leads_known (known := fun q => q 14 = 0#64 ∧ q 15 = s.pool ∧
    Keeps [2, 3, 4, 8, 9, 18, 20, 22, 23, 27] q u) ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
  rintro q ⟨q14, q15, same⟩
  refine leads_pause (known := fun mid => Changes [(x, 8), headOf s.pool 15] heap mid ∧
    readLE mid x 8 = readLE heap (headOf s.pool 15).1 8 ∧
    readLE mid (headOf s.pool 15).1 8 = x) ?_ ?_
  · refine ⟨by rv_fact, by rv_fact, ?_⟩
    rv_fact
    simp
  rintro mid ⟨one, link, head⟩
  have finish := fun out w count kept => finish mid out w one link head count kept
  have code' := (start mid (changes_frozen one (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by region, by region⟩))).code .addCoin
  clear one link head u9 u19 u20 u22 u23 flags empty pool
  rv_run code' 220
  refine leads_branch (fun large => ?_) fun small => ?_
  · rv_run code' 220
    refine leads_branch (fun none => ?_) fun some => ?_
    · rv_run code' 220
      exact .done (finish _ _ (by rv_fact) (by rv_keeps))
    · rv_run code' 220
      exact .done (finish _ _ (by rv_fact) (by rv_keeps))
  · rv_run code' 220
    exact .done (finish _ _ (by rv_fact) (by rv_keeps))

set_option maxRecDepth 65536 in
/-- The cache has no entry, so the function adds the new one to the table. -/
theorem storeInsert (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreMissing p lib H cell v s o r m x u heap) :
    Leads p lib ⟨coreRV64AddCoinBase + 528#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 544#64)
      (StoreReady p lib H B cell v coins s w under G o r m)) := by
  obtain ⟨node, u19, none, u24, u25, u26⟩ := now
  obtain ⟨⟨held, u9, u18, u20, u22, u23⟩, free, rest, links, chunks, cache, entry, step, low⟩ :=
    node
  have stack := site.stack
  have code' := held.setting.code .addCoin
  have top := held.top
  have kept := held.kept
  have start := fun _ : Unit => held
  obtain ⟨takenH, offH⟩ := step.stays site.stackTaken fun f mem =>
    (site.off f (List.mem_append_left _ mem)).symm
  rv_run code'
  refine leads_known (known := fun q => q 1 = coreRV64AddCoinBase + 542#64 ∧
    q 2 = r 2 - 128#64 ∧ q 10 = v + 368#64 ∧ q 11 = BitVec.ofNat 64 (s.bucketOf o) ∧
    q 12 = outPointHash s.k0 s.k1 o ∧ q 13 = x ∧ q 14 = 1#64 ∧
    Keeps [9, 18, 20, 22, 23] q u ∧ Keeps storeSame q u) ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro z ⟨z1, z2, z10, z11, z12, z13, z14, mine, same⟩
  have part : Part (r 2 - 128#64 - 4352#64, 4352) (r 2 - 4480#64, 4480) := by region
  obtain ⟨j, room, few⟩ := site.room
  rw [site.holds.cache.count_nat] at room
  rw [site.holds.cache.size_nat] at few
  have insert : InsertNodeSite p lib H v (s.allocated x free rest links chunks) (.blank x o) cell z
      heap := {
    setting := held.setting
    link := by rw [z1]; decide
    stack := by rw [z2]; region
    stackTaken := by rw [z2]; exact taken_part takenH part
    cache := cache
    off := fun f mem => by rw [z2]; exact (offH f mem).symm.mono part
    extra := rfl
    entry := entry
    blank := rfl
    plain := ⟨rfl, rfl⟩
    new := none
    table := z10
    bucket := z11
    code := z12
    node := z13
    one := z14
    less := by
      change s.entries.length < _
      omega
    room := ⟨j + 1, by
      refine step.through.room _ ?_
      have := B.room_heap room
      change H.room m (j + 1 + reserve s.count + _)
      rwa [show j + 1 + reserve s.count + 6 = j + 7 + reserve s.count by omega]⟩ }
  refine leads_handed (leads_insertNode insert) held.setting.host.keep ?_
  rintro q out top' kept' keeps ⟨q10, y, c, new⟩ frozen
  rw [z2] at top' new
  have copy : Copy heap out (r 2 - 128#64) (r 2 - 128#64) 128 := by
    refine new.step.copy (taken_part takenH (by region)) (List.forall_mem_append.mpr
      ⟨fun f mem => ((offH f mem).symm.mono (by region)).symm, List.forall_mem_singleton.mpr ?_⟩)
    region
  have frame : FrameHeld p lib H cell 128 104 storeSaves storeSame r q out :=
    held.after frozen copy (top'.trans top.symm) fun i mem =>
      (kept' i (by revert i; decide)).trans (same i mem)
  have added := site.holds.toCacheBelow.inserted (o := o) site.holds.cache step
    low (fun g mem => site.off g (List.mem_append_right _ mem)) part new frozen
  have keep {i : Nat} (mem : i ∈ [9, 18, 20, 22, 23]) : q i = u i :=
    (kept' i (by revert i; decide)).trans (mine i mem)
  obtain ⟨xs, ys, ready⟩ := added.entry site.holds.means none
  replace q10 : q 10 = x := q10
  have code' := frame.setting.code .addCoin
  have again := fun _ : Unit => frame
  have w9 := (keep (by decide)).trans u9
  have w18 := (keep (by decide)).trans u18
  have w20 := (keep (by decide)).trans u20
  have w22 := (keep (by decide)).trans u22
  have w23 := (keep (by decide)).trans u23
  rw [z1]
  clear insert keeps new added copy frame step low cache entry held keep kept' kept mine same
  rv_run code' 544
  refine reached ⟨⟨(again ()).after .refl (fun _ _ => rfl) ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩, y, xs, _, ys,
    ?_, ready⟩
  · rv_fact
  · rv_keeps
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
