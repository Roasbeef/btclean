import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheNew
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Inserted
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Opened
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.InsertNode

/-!
# `FetchCoin` makes a new entry on x86-64

The cache has no entry for the outpoint. The function makes a node with an empty entry and adds it
to the table.

Checked claims:

* `fetchNode`: the function reaches the return of the allocation with the new node.
* `fetchInsert`: the function reaches the question to the view below with the new entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheEntryAt CacheNew CacheShape CoinBase Entry
  OutPointAt Since ViewStep below_head cacheRoom cacheRoom_heap changes_frozen copy_trans
  changes_copy fixed_apart outPointHash part_slice poolParts reserve taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint}
  {k : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

/-- The outpoint is not in the pool. -/
theorem FetchSite.pointPool (site : FetchSite p lib H B v coins s w under G o k fs r m) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart (r 6, 36) f := by
  rcases site.still with fixed | ⟨-, off⟩
  · intro f mem
    have pooled := site.holds.cache.pooled
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fixed_apart (p := user p) pooled.object fixed).symm
    · exact (fixed_apart (p := user p) (pooled.blocks f mem).1 fixed).symm
  · exact site.holds.cache.off_pool fun f mem => (off f (List.mem_append_left _
      (List.mem_append_left _ mem))).symm

/-- The function has a node for the new entry. The registers of the call were `r`. -/
def FetchNode (p : Permissions) (lib : Library) (H : Heap (UserData p)) (v : Word)
    (s : CacheShape) (o : OutPoint) (fs : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop :=
  FetchOpened p lib H v s o fs r u m heap ∧ ∃ free rest links chunks,
    CacheAt (user p) H v (s.allocated (u 0) free rest links chunks) heap ∧
      CacheEntryAt (user p) H (.blank (u 0) o) heap ∧
      ViewStep (user p) H H.room (s.ranges v) [(r 4 - 4472#64, 4472)] 6 m
        ((s.allocated (u 0) free rest links chunks).ranges v) heap ∧ Copy m heap v v 56

set_option maxRecDepth 65536 in
/-- The function makes the node. -/
theorem fetchNode (site : FetchSite p lib H B v coins s w under G o k fs r m)
    (now : FetchOpened p lib H v s o fs r u m heap)
    (changes : Changes [(r 4 - 4472#64, 4472)] m heap) (none : u 0 = 0#64) :
    Leads p lib ⟨coreAMD64FetchCoinBase + 101#64, u, g, heap, fs⟩
      (Reached (coreAMD64FetchCoinBase + 187#64) fs (FetchNode p lib H v s o fs r m)) := by
  obtain ⟨stack, taken, off⟩ := site.near
  have frame := now.toFetchFrame
  have u3 := now.u3
  have u4 := frame.u4
  have u12 := now.u12
  have df := frame.df
  have host := frame.setting.host
  have top := site.top
  have offC : ∀ f ∈ s.ranges v, Apart f (r 4 - 4472#64, 4480) := fun f mem =>
    off f (List.mem_append_left _ mem)
  have objectOff := offC _ (.head _)
  have object : Owned (reads p) (writes p) 8 (v, 456) := site.holds.cache.object
  have code' := frame.setting.code .fetchCoin
  x_run code'
  x_run code'
  have push : Changes [(r 4 - 112#64, 32)] heap
      (storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551520#64) (r 6))
        (r 4 + 18446744073709551528#64) (v + 384#64)) (r 4 + 18446744073709551504#64)
        6951163#64) := by region
  have facts : readLE (storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551520#64) (r 6))
        (r 4 + 18446744073709551528#64) (v + 384#64)) (r 4 + 18446744073709551504#64)
        6951163#64) (r 4 - 96#64) 8 = r 6 ∧
      readLE (storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551520#64) (r 6))
        (r 4 + 18446744073709551528#64) (v + 384#64)) (r 4 + 18446744073709551504#64)
        6951163#64) (r 4 - 112#64) 8 = 6951163#64 := ⟨by x_fact, by x_fact⟩
  generalize storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551520#64) (r 6))
    (r 4 + 18446744073709551528#64) (v + 384#64)) (r 4 + 18446744073709551504#64)
    6951163#64 = mid at push facts ⊢
  obtain ⟨slot, ret⟩ := facts
  have later : Changes [(r 4 - 112#64, 32)] heap mid := push
  have all : Changes [(r 4 - 4472#64, 4472)] m mid :=
    changes.trans (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
  have offN : ∀ f ∈ s.ranges v ++ G, Apart (r 4 - 4472#64, 4472) f := fun f mem =>
    (off f mem).symm.mono (.head (by omega))
  have takenN : H.Owned m (r 4 - 4472#64) 4472 :=
    taken_part taken (.head (show 4472 ≤ 4480 by omega))
  obtain ⟨holds, step⟩ := site.holds.quiet all takenN stack.write offN
  have still : Frozen (user p) heap mid := changes_frozen (p := user p) push
    (by simpa using by region)
  have cache := holds.cache
  have takenM := step.through.owned taken off
  have still' := step.point site.point (site.still.imp id fun both => ⟨both.1, fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact both.2 q (List.mem_append_left _ mem)
    · rw [List.mem_singleton.mp mem]
      exact site.pointOff.mono (below_head (by have := site.deep; omega))⟩)
  have part : Part (r 4 - 4264#64, 4160) (r 4 - 4472#64, 4472) := by region
  obtain ⟨j, room⟩ := site.room
  have part' : Part (r 4 - 4264#64, 4160) (r 4 - 4472#64, 4480) := by region
  have slotOff : Apart (r 4 - 4264#64, 4160) (r 4 - 96#64, 8) := by region
  have owner : Part (v + 384#64, 8) (v, 456) := part_slice (o := 384) (by omega)
  have down : r 4 + 18446744073709551504#64 = r 4 - 112#64 := by bv_omega
  have arg : r 4 + 18446744073709551520#64 = r 4 - 96#64 := by bv_omega
  rw [down, arg]
  have node : NodeSite p lib H s.pool (r 6) o s.cells s.free s.rest s.links s.chunks fs
      (put (put (put u 7 (v + 384#64)) 6 (r 4 - 96#64)) 4 (r 4 - 112#64)) mid := by
    refine ⟨frame.setting.frozen still, ?link, ?df, ?stack, ?top, ?stackTaken, ?owner,
      ?ownerTaken, ?pool, ?arg, ?argTaken, ?key, still'.1, still'.2.imp id And.left,
      cache.pooled, ?stackOff, ?argOff, site.pointPool, ?zero, ?one, ?two, ?room⟩
    all_goals try simp only [↓readPut]
    case link =>
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df => x_fact
    case stack => region
    case top => region
    case stackTaken =>
      rw [show r 4 - 112#64 - 4152#64 = r 4 - 4264#64 by bv_omega]
      exact taken_part takenM (by region)
    case owner => region
    case ownerTaken => exact taken_part cache.taken owner
    case pool => exact cache.pool
    case arg => region
    case argTaken => exact taken_part takenM (by region)
    case key => exact slot
    case stackOff =>
      intro g mem
      rw [show r 4 - 112#64 - 4152#64 = r 4 - 4264#64 by bv_omega]
      exact (cache.off_pool (fun f inside => (offC f inside).symm) g mem).mono part'
    case argOff =>
      intro g mem
      exact (cache.off_pool (fun f inside => (offC f inside).symm) g mem).mono (by region)
    case zero =>
      rw [show r 4 - 112#64 - 4152#64 = r 4 - 4264#64 by bv_omega]
      exact ((objectOff.symm.mono part').mono_right owner)
    case one =>
      rw [show r 4 - 112#64 - 4152#64 = r 4 - 4264#64 by bv_omega]
      exact slotOff
    case two =>
      rw [show r 4 - 112#64 - 4152#64 = r 4 - 4264#64 by bv_omega]
      exact (site.pointOff.mono (below_head (by have := site.deep; omega))).mono part
    case room => exact ⟨j + B.cost + 1, cacheRoom_heap (step.through.room _ room)⟩
  refine leads_handed (leads_allocateNode node) host.keep ?_
  intro q g1 out top1 kept df1 keeps new same1
  simp only [↓readPut] at top1 ⊢
  rw [ret]
  have q3 : q 3 = v := (kept 3 (by decide)).trans (by simp only [↓readPut]; try exact u3)
  have q4 : q 4 = r 4 - 104#64 := by rw [top1]; bv_omega
  have q12 : q 12 = r 6 := (kept 12 (by decide)).trans (by simp only [↓readPut]; try exact u12)
  have q13 : q 13 = outPointHash s.k0 s.k1 o := (kept 13 (by decide)).trans
    (by simp only [↓readPut]; try exact now.u13)
  have q14 : q 14 = v + 368#64 := (kept 14 (by decide)).trans
    (by simp only [↓readPut]; try exact now.u14)
  have q15 : q 15 = BitVec.ofNat 64 (s.bucketOf o) := (kept 15 (by decide)).trans
    (by simp only [↓readPut]; try exact now.u15)
  have inner : Part (r 4 - 112#64 - 4152#64, 4152) (r 4 - 4472#64, 4472) := by
    rw [show r 4 - 112#64 - 4152#64 = r 4 - 4264#64 by bv_omega]
    region
  have away : ∀ g ∈ s.ranges v, Apart (r 4 - 112#64 - 4152#64, 4152) g := fun g mem =>
    (offN g (List.mem_append_left _ mem)).mono inner
  obtain ⟨free, rest, links, chunks, cache', entry, next, low⟩ :=
    CacheAt.node (S := (r 4 - 112#64 - 4152#64, 4152)) cache holds.means.whole away
      (by simpa only [NewNode, ↓readPut] using new) same1
  have first : ViewStep (user p) H H.room (s.ranges v) [(r 4 - 4472#64, 4472)] 0 m (s.ranges v)
      mid :=
    .beside (Since.changes all (List.forall_mem_singleton.mpr takenN)) step.still
      (Since.changes (H := H) all (List.forall_mem_singleton.mpr takenN)).room
  have both := first.trans next (List.forall_mem_singleton.mpr (.inl
    ⟨_, List.mem_append_right _ (.head _), inner⟩))
  rw [Nat.zero_add] at both
  have lowM : Copy m mid v v 56 := changes_copy all (List.forall_mem_singleton.mpr
    ((offN _ (List.mem_append_left _ (.head _))).mono_right (.head (by omega))))
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4472#64, 4480) := by region
  have kept1 : Copy heap mid (r 4 - 64#64) (r 4 - 64#64) 72 :=
    changes_copy push (List.forall_mem_singleton.mpr (by region))
  have kept2 : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine next.copy (taken_part takenM saved) (List.forall_mem_append.mpr
      ⟨fun g mem => (offC g mem).mono_right saved, List.forall_mem_singleton.mpr ?_⟩)
    rw [show r 4 - 112#64 - 4152#64 = r 4 - 4264#64 by bv_omega]
    region
  have after : FetchFrame p lib H fs r q m out :=
    frame.after (still.trans same1) (copy_trans kept2 kept1) df1 (q4.trans u4.symm)
  exact reached ⟨⟨after, q3, q12, q13, q14, q15⟩, free, rest, links, chunks, cache', entry, both,
    copy_trans low lowM⟩

/-- The function has added the new entry, and RBP holds its address. -/
def FetchAdded (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (B : CoinBase (user p) H) (v : Word) (s : CacheShape) (w : Word) (under : UtxoSet)
    (G : List (Word × Nat)) (o : OutPoint) (fs : Word) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop :=
  FetchOpened p lib H v s o fs r u m heap ∧
    ∃ z, CacheNew (user p) H coreAMD64CacheSlots B v s w under G o (r 4 - 4472#64, 4472) m (u 5)
      z heap

set_option maxRecDepth 65536 in
/-- The function adds the node to the table. -/
theorem fetchInsert (site : FetchSite p lib H B v coins s w under G o k fs r m)
    (none : ∀ e ∈ s.entries, e.key ≠ o) (now : FetchNode p lib H v s o fs r m u heap) :
    Leads p lib ⟨coreAMD64FetchCoinBase + 187#64, u, g, heap, fs⟩
      (Reached (coreAMD64FetchCoinBase + 227#64) fs
        (FetchAdded p lib H B v s w under G o fs r m)) := by
  obtain ⟨stack, taken, off⟩ := site.near
  obtain ⟨opened, free, rest, links, chunks, cache, entry, step, low⟩ := now
  have frame := opened.toFetchFrame
  have u4 := frame.u4
  have u3 := opened.u3
  have u12 := opened.u12
  have u13 := opened.u13
  have u14 := opened.u14
  have u15 := opened.u15
  have df := frame.df
  have host := frame.setting.host
  have top := site.top
  have offC : ∀ f ∈ s.ranges v, Apart f (r 4 - 4472#64, 4480) := fun f mem =>
    off f (List.mem_append_left _ mem)
  have offN : ∀ f ∈ s.ranges v, Apart (r 4 - 4472#64, 4472) f := fun f mem =>
    (offC f mem).symm.mono (.head (by omega))
  have takenN : H.Owned m (r 4 - 4472#64) 4472 :=
    taken_part taken (.head (show 4472 ≤ 4480 by omega))
  obtain ⟨takenH, offH⟩ := step.stays takenN fun f mem => (offN f mem).symm
  obtain ⟨takenW, offW⟩ := step.stays taken offC
  have code' := frame.setting.code .fetchCoin
  x_run code'
  have push : Changes [(r 4 - 112#64, 40)] heap
      (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551536#64) (u 0))
        (r 4 + 18446744073709551504#64) 6951191#64) := by region
  have ret : readLE (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551536#64) (u 0))
      (r 4 + 18446744073709551504#64) 6951191#64) (r 4 - 112#64) 8 = 6951191#64 := by x_fact
  generalize storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551536#64) (u 0))
    (r 4 + 18446744073709551504#64) 6951191#64 = mid at push ret ⊢
  rw [show r 4 + 18446744073709551504#64 = r 4 - 112#64 by bv_omega]
  have slotPart : Part (r 4 - 112#64, 40) (r 4 - 4472#64, 4472) := by region
  have still : Frozen (user p) heap mid := changes_frozen (p := user p) push
    (by simpa using by region)
  generalize eq : s.allocated (u 0) free rest links chunks = t at cache entry step offH offW
  have more : Since H [] [(r 4 - 112#64, 40)] 0 heap mid := Since.changes (H := H) push
    (List.forall_mem_singleton.mpr (taken_part takenH slotPart))
  have slotOff : ∀ f ∈ t.ranges v, Apart (r 4 - 112#64, 40) f := fun f mem =>
    (offH f mem).symm.mono slotPart
  have cache' := cache.through (F := []) more.plain (List.forall_mem_singleton.mpr slotOff)
  have extra : t.extra = [(Entry.blank (u 0) o).range] := eq ▸ rfl
  have lone : (Entry.blank (u 0) o).range ∈ t.cells :=
    CacheShape.lone_cell (List.mem_append_right _ (extra ▸ .head _))
  have entry' := entry.lone rfl (F := []) more.plain (by simp) (by
    simpa using ((cache.pooled.off (CacheShape.cell_mem lone) (cache.off_pool slotOff)).mono_right
      (part_slice (o := 8) (k := 112) (by omega))))
  have next : ViewStep (user p) H H.room (t.ranges v) [(r 4 - 112#64, 40)] 0 heap (t.ranges v)
      mid :=
    .beside more still more.room
  have both := step.trans next (List.forall_mem_singleton.mpr (.inl
    ⟨_, List.mem_append_right _ (.head _), slotPart⟩))
  have lowM : Copy heap mid v v 56 := changes_copy push (List.forall_mem_singleton.mpr
    ((slotOff _ (.head _)).mono_right (.head (by omega))))
  have takenM := more.plain.owned (F := []) takenH (by simp)
  obtain ⟨j, room, few⟩ := site.room
  rw [site.holds.cache.count_nat] at room
  rw [site.holds.cache.size_nat] at few
  have part : Part (r 4 - 112#64 - 4360#64, 4360) (r 4 - 4472#64, 4472) := by
    rw [show r 4 - 112#64 - 4360#64 = r 4 - 4472#64 by bv_omega]
    region
  have inner : InsertNodeSite p lib H v t (.blank (u 0) o) fs
      (put (put (put (put (put (put u 8 1#64) 7 (v + 368#64)) 6 (BitVec.ofNat 64 (s.bucketOf o))) 4
        (r 4 - 112#64)) 2 (outPointHash s.k0 s.k1 o)) 1 (u 0))
      mid := by
    refine ⟨frame.setting.frozen still, ?link, ?df, ?stack, ?top, ?stackTaken, cache', ?off, extra,
      entry', rfl, ⟨rfl, rfl⟩, ?new, ?table, ?bucket, ?code, ?node, ?one, ?less, ?room⟩
    all_goals try simp only [↓readPut]
    case link =>
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df => x_fact
    case stack =>
      rw [show r 4 - 112#64 - 4360#64 = r 4 - 4472#64 by bv_omega]
      region
    case top => region
    case stackTaken =>
      rw [show r 4 - 112#64 - 4360#64 = r 4 - 4472#64 by bv_omega]
      exact taken_part takenM (.head (by omega))
    case off =>
      intro g mem
      rw [show r 4 - 112#64 - 4360#64 = r 4 - 4472#64 by bv_omega]
      exact (offH g mem).symm.mono (.head (by omega))
    case new => rw [← eq]; exact none
    case bucket => rw [← eq]; rfl
    case code => rw [← eq]; rfl
    case less =>
      rw [← eq]
      change s.entries.length < _
      omega
    case room =>
      refine ⟨j + B.cost + 1, ?_⟩
      rw [← eq]
      refine both.through.room _ ?_
      have := B.room_heap room
      change H.room m (j + B.cost + 1 + reserve s.count + _)
      rwa [show j + B.cost + 1 + reserve s.count + (6 + 0) =
        j + (B.cost + 7) + reserve s.count by omega]
  refine leads_handed (leads_insertNode inner) host.keep ?_
  intro q g1 out top1 kept df1 keeps result same1
  obtain ⟨q0, y, c, new⟩ := result
  simp only [↓readPut] at top1 new ⊢
  rw [ret]
  have q3 : q 3 = v := (kept 3 (by decide)).trans (by simp only [↓readPut]; try exact opened.u3)
  have q4 : q 4 = r 4 - 104#64 := by rw [top1]; bv_omega
  have q12 : q 12 = r 6 := (kept 12 (by decide)).trans
    (by simp only [↓readPut]; try exact opened.u12)
  have q13 : q 13 = outPointHash s.k0 s.k1 o := (kept 13 (by decide)).trans
    (by simp only [↓readPut]; try exact u13)
  have q14 : q 14 = v + 368#64 := (kept 14 (by decide)).trans
    (by simp only [↓readPut]; try exact u14)
  have q15 : q 15 = BitVec.ofNat 64 (s.bucketOf o) := (kept 15 (by decide)).trans
    (by simp only [↓readPut]; try exact u15)
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4472#64, 4480) := by region
  have gap : Apart (r 4 - 112#64 - 4352#64, 4352) (r 4 - 64#64, 72) := by
    rw [show r 4 - 112#64 - 4352#64 = r 4 - 4464#64 by bv_omega]
    region
  have kept1 : Copy heap mid (r 4 - 64#64) (r 4 - 64#64) 72 :=
    changes_copy push (List.forall_mem_singleton.mpr (by region))
  have kept2 : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 :=
    new.step.copy (taken_part (more.plain.owned (F := []) takenW (by simp)) saved)
      (List.forall_mem_append.mpr ⟨fun g mem => (offW g mem).mono_right saved,
        List.forall_mem_singleton.mpr gap⟩)
  have after : FetchFrame p lib H fs r q m out :=
    frame.after (still.trans same1) (copy_trans kept2 kept1) df1 (q4.trans u4.symm)
  rw [← eq] at both new
  have added := site.holds.toCacheBelow.inserted (o := o) site.holds.cache both
    (copy_trans lowM low) (fun g mem => (off g (List.mem_append_right _ mem)).symm.mono
      (.head (show 4472 ≤ 4480 by omega)))
    (show Part (r 4 - 112#64 - 4352#64, 4352) (r 4 - 4472#64, 4472) by
      rw [show r 4 - 112#64 - 4352#64 = r 4 - 4464#64 by bv_omega]
      region) new same1
  have code2 := after.setting.code .fetchCoin
  x_run code2 227
  have done : FetchOpened p lib H v s o fs r (put (put q 5 (u 0)) 0 1#64) m out := by
    refine ⟨after.after .refl (fun _ _ => rfl) (by x_fact) (by x_fact), ?_, ?_, ?_, ?_, ?_⟩
    all_goals x_fact
  have result : ∀ x : Word, x = u 0 → CacheNew (user p) H coreAMD64CacheSlots B v s w under G o
      (r 4 - 4472#64, 4472) m x y out := fun x eq => eq ▸ added
  exact reached ⟨done, y, result _ (by x_fact)⟩

end BtcLean.Impl.ISA.X86.Chain
