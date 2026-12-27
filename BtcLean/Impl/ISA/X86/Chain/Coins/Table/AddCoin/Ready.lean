import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Entry
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin.Find
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.InsertNode

/-!
# The entry of `AddCoin` on x86-64

After the lookup the function has the entry of the outpoint. It is an entry that the cache had, or
the new one.

Checked claims:

* `storeReturned`: the function puts the new node back when the cache has an entry.
* `storeInsert`: the function adds the new entry to the table.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheEntryAt CacheHolds CacheShape CoinBase Entry
  Since StoreEntry ViewStep changes_copy changes_frozen copy_trans headOf head_part part_slice
  reserve taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w x fs d : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)}
  {o : OutPoint} {c : Coin} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

/-- The address of the entry is in RBX. -/
def StoreReady (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (fs v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word)
    (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop :=
  StoreFrame p lib H fs r u m heap ∧ u 12 = v ∧ u 5 = r 2 ∧ ∃ z xs e ys, u 3 = e.node ∧
    StoreEntry (user p) H coreAMD64CacheSlots B v coins s w under G o (r 4 - 4504#64, 4504) m z xs
      e ys heap

/-- Where the lookup ends. The caller allows a replacement, or not. -/
def StoreChoice (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (fs v : Word) (coins : UtxoSet) (s : CacheShape) (w : Word)
    (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint) (r : Nat → Word) (m : Memory)
    (t : State) : Prop :=
  (r 1).setWidth 8 ≠ 0#8 ∧ Reached (coreAMD64AddCoinBase + 325#64) fs
      (StoreReady p lib H B fs v coins s w under G o r m) t ∨
    (r 1).setWidth 8 = 0#8 ∧ Reached (coreAMD64AddCoinBase + 619#64) fs
      (StoreReady p lib H B fs v coins s w under G o r m) t

set_option maxRecDepth 65536 in
/-- The cache has an entry, so the new node goes back to the pool. -/
theorem storeReturned (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreFound p lib H fs v s o r m x u heap) :
    Leads p lib ⟨coreAMD64AddCoinBase + 233#64, u, f, heap, fs⟩
      (StoreChoice p lib H B fs v coins s w under G o r m) := by
  obtain ⟨node, u15, xs, e, ys, order, key, u3⟩ := now
  have offS := node.cellOff site
  obtain ⟨held, free, rest, links, chunks, cache, entry, step, low⟩ := node
  have offC : ∀ f ∈ s.ranges v, Apart f (r 4 - 4504#64, 4512) := fun f mem =>
    site.off f (List.mem_append_left _ mem)
  obtain ⟨takenH, offH⟩ := step.stays site.stackTaken offC
  have at_ : e ∈ (s.allocated x free rest links chunks).entries := by
    change e ∈ s.entries
    exact order ▸ by simp
  have ownE : Owned (reads p) (writes p) 8 (e.node, 120) := (cache.entries e at_).own
  have ownX : Owned (reads p) (writes p) 8 (x, 120) := entry.own
  have flags : readLE heap (x + 64#64) 1 = 0#64 := entry.flags
  have empty : readLE heap (x + 108#64) 4 = 0#64 := by
    have spent := entry.coin
    have := (spent.resolve_left (by simp)).size
    rwa [BitVec.add_assoc] at this
  have pool : readLE heap (v + 384#64) 8 = s.pool := cache.pool
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have ownP : Owned (reads p) (writes p) 8 (s.pool, 200) := cache.pooled.object
  have code' := held.setting.code .addCoin
  have u4 := held.u4
  have u12 := held.u12
  have u14 := held.u14
  have df := held.df
  have stack := site.stack
  have offE : Apart (x, 120) (e.node, 120) :=
    cache.lone_apart (List.mem_append_right _ (.head _)) at_
  have offP : Apart (v + 256#64, 200) (s.pool, 200) := cache.pool_off _ (.head _)
  have lone : (x, 120) ∈ (s.allocated x free rest links chunks).cells :=
    CacheShape.lone_cell (List.mem_append_right _ (.head _))
  have offPX : Apart (s.pool, 200) (x, 120) := ((cache.pooled.idle (.head _)).2.1 _ lone).symm
  have offPE : Apart (s.pool, 200) (e.node, 120) :=
    ((cache.pooled.idle (.head _)).2.1 _ (CacheShape.entry_cell at_)).symm
  have offVX : Apart (v, 456) (x, 120) := cache.cell_off (CacheShape.cell_mem lone)
  have offVE : Apart (v, 456) (e.node, 120) := cache.node_object at_
  have offSV : Apart (v, 456) (r 4 - 4504#64, 4512) := offH _ (.head _)
  have offSP : Apart (s.pool, 200) (r 4 - 4504#64, 4512) := offSV.mono cache.pool_part
  have choose (mid out : Memory) (q : Nat → Word) (g : Flags)
      (one : Changes [(x, 8), headOf s.pool 15] heap mid)
      (link : readLE mid x 8 = readLE heap (headOf s.pool 15).1 8)
      (head : readLE mid (headOf s.pool 15).1 8 = x)
      (count : Changes [(v + 448#64, 8)] mid out)
      (dfq : Forward q) (kept : Keeps [3, 4, 5, 12] q u) (pc : Word)
      (way : (r 1).setWidth 8 ≠ 0#8 ∧ pc = coreAMD64AddCoinBase + 325#64 ∨
        (r 1).setWidth 8 = 0#8 ∧ pc = coreAMD64AddCoinBase + 619#64) :
      Leads p lib ⟨pc, q, g, out, fs⟩
        (StoreChoice p lib H B fs v coins s w under G o r m) := by
    have ready := site.holds.returned cache step low (fun g mem =>
      (site.off g (List.mem_append_right _ mem)).symm.mono (.head (by omega))) order key one link
      head count
    have all : Changes [(x, 8), headOf s.pool 15, (v + 448#64, 8)] heap out :=
      (one.mono (by simp)).trans (count.mono (by simp))
    have still : Frozen (user p) heap out := by
      refine changes_frozen (p := user p) all ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨by region, by region, by region⟩
    have copy : Copy heap out (r 4 - 64#64) (r 4 - 64#64) 72 := by
      refine changes_copy all ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨by region, by region, by region⟩
    have after : StoreFrame p lib H fs r q m out :=
      held.toStoreFrame.after still copy dfq (kept 4 (by decide))
    have state : StoreReady p lib H B fs v coins s w under G o r m q out :=
      ⟨after, (kept 12 (by decide)).trans u12, (kept 5 (by decide)).trans held.u5, _, xs, e, ys,
        (kept 3 (by decide)).trans u3, ready⟩
    rcases way with ⟨allow, rfl⟩ | ⟨deny, rfl⟩
    · exact .done (.inl ⟨allow, rfl, rfl, state⟩)
    · exact .done (.inr ⟨deny, rfl, rfl, state⟩)
  x_run code'
  x_run code'
  x_run code'
  have push : Changes [(x, 8), (s.pool + 152#64, 8)] heap
      (storeLE 8 (storeLE 8 heap x (readLE heap (s.pool + 152#64) 8)) (s.pool + 152#64) x) := by
    region
  have facts : readLE (storeLE 8 (storeLE 8 heap x (readLE heap (s.pool + 152#64) 8))
        (s.pool + 152#64) x) x 8 = readLE heap (s.pool + 152#64) 8 ∧
      readLE (storeLE 8 (storeLE 8 heap x (readLE heap (s.pool + 152#64) 8))
        (s.pool + 152#64) x) (s.pool + 152#64) 8 = x := ⟨by x_fact, by x_fact⟩
  generalize storeLE 8 (storeLE 8 heap x (readLE heap (s.pool + 152#64) 8))
    (s.pool + 152#64) x = mid at push facts code' ⊢
  obtain ⟨link, head⟩ := facts
  have still : Frozen (user p) heap mid := changes_frozen (p := user p) push (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨by region, by region⟩)
  have code2 := held.setting.code.frozen still .addCoin
  have finish (q : Nat → Word) (g : Flags) (dfq : Forward q) (kept : Keeps [3, 4, 5, 12, 14] q u) :
      Leads p lib ⟨coreAMD64AddCoinBase + 308#64, q, g, mid, fs⟩
        (StoreChoice p lib H B fs v coins s w under G o r m) := by
    have q12 : q 12 = v := (kept 12 (by decide)).trans u12
    have q14 : q 14 = BitVec.setWidth 64 (BitVec.setWidth 32 (r 1)) :=
      (kept 14 (by decide)).trans u14
    x_run code2
    have count : Changes [(v + 448#64, 8)] mid
        (storeLE 8 mid (v + 448#64) (readLE heap (v + 448#64) 8 - q 0)) := by region
    have byte : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (r 1))) =
        (r 1).setWidth 8 := by
      rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega)]
    have back : Keeps [3, 4, 5, 12] q u := fun i mem => kept i (by
      revert mem
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
    rw [byte]
    refine leads_branch (fun deny => ?_) fun allow => ?_
    · exact choose _ _ _ _ push link head count dfq back _ (.inr ⟨deny, rfl⟩)
    · exact choose _ _ _ _ push link head count dfq back _ (.inl ⟨allow, rfl⟩)
  refine leads_branch (fun large => ?_) fun small => ?_
  · x_run code2 308
    refine finish _ _ ?_ ?_
    · simpa [Forward, put] using df
    · intro i mem
      obtain rfl | rfl | rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 12 ∨ i = 14 := by
        simpa using mem
      all_goals rfl
  · refine finish _ _ ?_ ?_
    · simpa [Forward, put] using df
    · intro i mem
      obtain rfl | rfl | rfl | rfl | rfl : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 12 ∨ i = 14 := by
        simpa using mem
      all_goals rfl

set_option maxRecDepth 65536 in
/-- The cache has no entry, so the function adds the new one to the table. -/
theorem storeInsert (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreMissing p lib H fs v s o r m x u heap) :
    Leads p lib ⟨coreAMD64AddCoinBase + 585#64, u, f, heap, fs⟩
      (StoreChoice p lib H B fs v coins s w under G o r m) := by
  obtain ⟨node, u15, none, u6, u10, table⟩ := now
  obtain ⟨held, free, rest, links, chunks, cache, entry, step, low⟩ := node
  have host := held.setting.host
  have code' := held.setting.code .addCoin
  have u4 := held.u4
  have u12 := held.u12
  have u14 := held.u14
  have df := held.df
  have stack := site.stack
  have offC : ∀ f ∈ s.ranges v, Apart f (r 4 - 4504#64, 4512) := fun f mem =>
    site.off f (List.mem_append_left _ mem)
  obtain ⟨takenH, offH⟩ := step.stays site.stackTaken offC
  obtain ⟨j, room, few⟩ := site.room
  rw [site.holds.cache.count_nat] at room
  rw [site.holds.cache.size_nat] at few
  x_run code'
  have push : Changes [(r 4 - 144#64, 8)] heap
      (storeLE 8 heap (r 4 + 18446744073709551472#64) 6947519#64) := by region
  have ret : readLE (storeLE 8 heap (r 4 + 18446744073709551472#64) 6947519#64)
      (r 4 - 144#64) 8 = 6947519#64 := by x_fact
  generalize storeLE 8 heap (r 4 + 18446744073709551472#64) 6947519#64 = mid at push ret ⊢
  have down : r 4 + 18446744073709551472#64 = r 4 - 144#64 := by bv_omega
  rw [down]
  have still : Frozen (user p) heap mid := changes_frozen (p := user p) push
    (by simpa using by region)
  have since : Since H [] [(r 4 - 144#64, 8)] 0 heap mid := Since.changes (H := H) push
    (List.forall_mem_singleton.mpr (taken_part takenH
      (show Part (r 4 - 144#64, 8) (r 4 - 4504#64, 4512) by region)))
  have cache' := cache.through (F := []) since.plain (List.forall_mem_singleton.mpr
    fun f mem => (offH f mem).symm.mono (show Part (r 4 - 144#64, 8) (r 4 - 4504#64, 4512) by
      region))
  have lone : (Entry.blank x o).range ∈ (s.allocated x free rest links chunks).cells :=
    CacheShape.lone_cell (List.mem_append_right _ (.head _))
  have entry' := entry.lone rfl (F := []) since.plain (by simp) (by
    simpa using ((cache.pooled.off (CacheShape.cell_mem lone) (cache.off_pool
      fun f mem => (offH f mem).symm.mono
        (show Part (r 4 - 144#64, 8) (r 4 - 4504#64, 4512) by region))).mono_right
      (part_slice (o := 8) (k := 112) (by omega))))
  have next : ViewStep (user p) H H.room ((s.allocated x free rest links chunks).ranges v)
      [(r 4 - 144#64, 8)] 0 heap ((s.allocated x free rest links chunks).ranges v) mid :=
    .beside since still since.room
  have part : Part (r 4 - 144#64, 8) (r 4 - 4504#64, 4504) := by region
  have both := step.trans next (List.forall_mem_singleton.mpr (.inl
    ⟨_, List.mem_append_right _ (.head _), part⟩))
  have lowM : Copy heap mid v v 56 := changes_copy push (List.forall_mem_singleton.mpr
    (((offC _ (by exact .head _)).symm.mono
      (show Part (r 4 - 144#64, 8) (r 4 - 4504#64, 4512) by region)).mono_right
      (.head (by omega))))
  have takenM := since.plain.owned (F := []) takenH (by simp)
  have down4 : Part (r 4 - 144#64 - 4360#64, 4360) (r 4 - 4504#64, 4504) := by
    rw [show r 4 - 144#64 - 4360#64 = r 4 - 4504#64 by bv_omega]
    region
  have inner : InsertNodeSite p lib H v (s.allocated x free rest links chunks) (.blank x o) fs
      (put (put (put (put (put u 8 1#64) 7 (v + 368#64)) 4 (r 4 - 144#64)) 2
        (RV64.Chain.outPointHash s.k0 s.k1 o)) 1 x) mid := by
    refine ⟨held.setting.frozen still, ?link, ?df, ?stack, ?top, ?stackTaken, cache', ?off, rfl,
      entry', rfl, ⟨rfl, rfl⟩, none, ?table, ?bucket, ?code, ?node, ?one, ?less, ?room⟩
    all_goals try simp only [↓readPut]
    case link =>
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df => simpa [Forward, put] using df
    case stack =>
      rw [show r 4 - 144#64 - 4360#64 = r 4 - 4504#64 by bv_omega]
      region
    case top => region
    case stackTaken =>
      rw [show r 4 - 144#64 - 4360#64 = r 4 - 4504#64 by bv_omega]
      exact taken_part takenM (.head (by omega))
    case off =>
      intro g mem
      rw [show r 4 - 144#64 - 4360#64 = r 4 - 4504#64 by bv_omega]
      exact (offH g mem).symm.mono (.head (by omega))
    case bucket => rfl
    case code => rfl
    case less =>
      change s.entries.length < _
      omega
    case room =>
      refine ⟨j + 1, both.through.room _ ?_⟩
      have := B.room_heap room
      change H.room m (j + 1 + reserve s.count + _)
      rwa [show j + 1 + reserve s.count + (6 + 0) = j + 7 + reserve s.count by omega]
  refine leads_handed (leads_insertNode inner) host.keep ?_
  intro q g1 out top1 kept df1 keeps result same1
  obtain ⟨q0, y, k, new⟩ := result
  simp only [↓readPut] at top1 new ⊢
  rw [ret]
  have q4 : q 4 = r 4 - 136#64 := by rw [top1]; bv_omega
  have q5 : q 5 = r 2 := (kept 5 (by decide)).trans
    (by simp only [↓readPut]; try exact held.u5)
  have q12 : q 12 = v := (kept 12 (by decide)).trans (by simp only [↓readPut]; try exact u12)
  have q14 : q 14 = BitVec.setWidth 64 (BitVec.setWidth 32 (r 1)) :=
    (kept 14 (by decide)).trans (by simp only [↓readPut]; try exact u14)
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4504#64, 4512) := by region
  have gap : Apart (r 4 - 144#64 - 4352#64, 4352) (r 4 - 64#64, 72) := by
    rw [show r 4 - 144#64 - 4352#64 = r 4 - 4496#64 by bv_omega]
    region
  have kept1 : Copy heap mid (r 4 - 64#64) (r 4 - 64#64) 72 :=
    changes_copy push (List.forall_mem_singleton.mpr (by region))
  have kept2 : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 :=
    new.step.copy (taken_part takenM saved)
      (List.forall_mem_append.mpr ⟨fun g mem => (offH g mem).mono_right saved,
        List.forall_mem_singleton.mpr gap⟩)
  have after : StoreFrame p lib H fs r q m out :=
    held.toStoreFrame.after (still.trans same1) (copy_trans kept2 kept1) df1
      (q4.trans u4.symm)
  have added := site.holds.toCacheBelow.inserted (o := o) site.holds.cache both
    (copy_trans lowM low) (fun g mem => (site.off g (List.mem_append_right _ mem)).symm.mono
      (.head (show 4504 ≤ 4512 by omega)))
    (show Part (r 4 - 144#64 - 4352#64, 4352) (r 4 - 4504#64, 4504) by
      rw [show r 4 - 144#64 - 4352#64 = r 4 - 4496#64 by bv_omega]
      region) new same1
  obtain ⟨xs, ys, ready⟩ := added.entry site.holds.means none
  have code2 := after.setting.code .addCoin
  have byte : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (r 1))) =
      (r 1).setWidth 8 := by
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega)]
  have state (w' : Nat → Word) (dfw : Forward w') (same : Keeps [3, 4, 5, 12] w' (put q 3 x)) :
      StoreReady p lib H B fs v coins s w under G o r m w' out := by
    have w4 : w' 4 = q 4 := (same 4 (by decide)).trans rfl
    refine ⟨after.after .refl (fun _ _ => rfl) dfw w4, (same 12 (by decide)).trans ?_,
      (same 5 (by decide)).trans ?_, _, xs, _, ys, (same 3 (by decide)).trans ?_, ready⟩
    · simpa only [put, ite_eq_right (by decide : ¬(12 : Nat) = 3)] using q12
    · simpa only [put, ite_eq_right (by decide : ¬(5 : Nat) = 3)] using q5
    · rfl
  x_run code2
  rw [byte]
  have dfq : Forward (put q 3 x) := by simpa [Forward, put] using df1
  refine leads_branch (fun deny => ?_) fun allow => ?_
  · exact .done (.inr ⟨deny, rfl, rfl, state _ dfq fun _ _ => rfl⟩)
  · exact .done (.inl ⟨allow, rfl, rfl, state _ dfq fun _ _ => rfl⟩)

end BtcLean.Impl.ISA.X86.Chain
