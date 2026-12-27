import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheNew
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.Look
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode
import BtcLean.Impl.ISA.RV64.Chain.Coins.ViewStep

/-!
# `FetchCoin` makes a new entry

The cache has no entry for the outpoint. The function makes a node with an empty entry and adds it
to the table.

Checked claims:

* `fetchNew`: the function reaches the question to the view below with the new entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {k : Nat}
  {cell : Word} {r u : Nat → Word} {m heap : Memory}

/-- The outpoint is not in the pool. -/
theorem FetchSite.pointPool (site : FetchSite p lib H B v coins s w under G o k cell r m) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart (r 11, 36) f := fun f mem => by
  rcases site.still with fixed | ⟨-, off⟩
  · have pooled := site.holds.cache.pooled
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fixed_apart pooled.object fixed).symm
    · exact (fixed_apart (pooled.blocks f mem).1 fixed).symm
  · exact (off f (by simp [CacheShape.ranges, mem])).symm

/-- The function has a node for the new entry. The registers of the call were `r`. -/
def FetchNode (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (o : OutPoint) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop :=
  FetchOpened p lib H cell v s o r u heap ∧ ∃ free rest links chunks,
    CacheAt p H v (s.allocated (u 10) free rest links chunks) heap ∧
      CacheEntryAt p H (.blank (u 10) o) heap ∧
      ViewStep p H H.room (s.ranges v) [(r 2 - 4448#64, 4448)] 6 m
        ((s.allocated (u 10) free rest links chunks).ranges v) heap ∧ Copy m heap v v 392

set_option maxRecDepth 65536 in
/-- The function makes the node. -/
theorem fetchNode (site : FetchSite p lib H B v coins s w under G o k cell r m)
    (now : FetchOpened p lib H cell v s o r u heap)
    (changes : Changes [(r 2 - 4448#64, 4448)] m heap) (none : u 10 = 0#64) :
    Leads p lib ⟨coreRV64FetchCoinBase + 82#64, u, heap⟩ (Reached (coreRV64FetchCoinBase + 210#64)
      (FetchNode p lib H cell v s o r m)) := by
  obtain ⟨stack, taken, off⟩ := site.near
  obtain ⟨held, u8, u9, u19, u20, u21, u22⟩ := now
  have code' := held.setting.code .fetchCoin
  have top := held.top
  have kept := held.kept
  have start := fun _ : Unit => held
  have object := site.holds.cache.object
  have objectOff := off _ (.head _)
  replace changes := fun _ : Unit => changes
  rv_run code' 196
  rv_run code'
  refine leads_known (known := fun q => q 1 = coreRV64FetchCoinBase + 210#64 ∧
    q 2 = r 2 - 96#64 ∧ q 10 = v + 384#64 ∧ q 11 = r 2 - 96#64 ∧
    Keeps [8, 9, 19, 20, 21, 22] q u ∧ Keeps fetchSame q u) ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro z ⟨z1, z2, z10, z11, mine, same⟩
  refine leads_pause (known := fun out => Changes [(r 2 - 96#64, 24)] heap out ∧
    readLE out (r 2 - 96#64) 8 = r 11) ?_ ?_
  · refine ⟨?_, ?_⟩ <;> rv_fact
  rintro mid ⟨more, slot⟩
  have all : Changes [(r 2 - 4448#64, 4448)] m mid := by
    have changes := changes ()
    rv_fact
  obtain ⟨holds, step⟩ := site.holds.quiet all taken stack.write off
  have still : Frozen p heap mid := changes_frozen more (by simpa using by region)
  have frame : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r z mid :=
    (start ()).upper (n := 72) still (changes_copy more (List.forall_mem_singleton.mpr
      (by region))) (z2.trans top.symm) same
  have cache := holds.cache
  have offC : ∀ f ∈ s.ranges v, Apart (r 2 - 4448#64, 4448) f := fun f mem =>
    off f (List.mem_append_left _ mem)
  have part : Part (r 2 - 96#64 - 4144#64, 4144) (r 2 - 4448#64, 4448) := by region
  have slotPart : Part (r 2 - 96#64, 8) (r 2 - 4448#64, 4448) := by region
  have inPool (f : Word × Nat) (mem : f ∈ poolParts s.pool s.links s.chunks) : f ∈ s.ranges v :=
    .tail _ (List.mem_append_left _ mem)
  have takenM := step.through.owned taken fun f mem => (off f mem).symm
  have still' := step.point site.point (site.still.imp id fun both => ⟨both.1, fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact both.2 q (List.mem_append_left _ mem)
    · rw [List.mem_singleton.mp mem]
      exact site.pointOff.mono site.nearPart⟩)
  obtain ⟨j, room⟩ := site.room
  have node : NodeSite p lib H s.pool (r 11) o s.cells s.free s.rest s.links s.chunks cell z
      mid := {
    setting := frame.setting
    link := by rw [z1]; decide
    stack := by rw [z2]; region
    stackTaken := by rw [z2]; exact taken_part takenM part
    owner := by rw [z10]; have := object.toShown; region
    ownerTaken := by rw [z10]; exact taken_part cache.taken (part_slice (o := 384) (by omega))
    pool := by rw [z10]; exact cache.pool
    arg := by rw [z11]; have := stack.toShown; region
    argTaken := by rw [z11]; exact taken_part takenM slotPart
    key := by rw [z11]; exact slot
    point := still'.1
    pointStill := still'.2.imp id And.left
    pooled := cache.pooled
    stackOff := fun f mem => by rw [z2]; exact (offC f (inPool f mem)).mono part
    argOff := fun f mem => by rw [z11]; exact (offC f (inPool f mem)).mono slotPart
    pointOff := site.pointPool
    zero := by rw [z2, z10]; region
    one := by rw [z2, z11]; region
    two := by
      rw [z2]
      exact (site.pointOff.mono site.nearPart).mono part
    room := ⟨j + B.cost + 1, cacheRoom_heap (step.through.room _ room)⟩ }
  refine leads_handed (leads_allocateNode node) frame.setting.host.keep ?_
  intro q out top' kept' keeps new frozen
  rw [z2] at top'
  have away : ∀ f ∈ s.ranges v, Apart (z 2 - 4144#64, 4144) f := fun f mem => by
    rw [z2]
    exact (offC f mem).mono part
  obtain ⟨free, rest, links, chunks, cache', entry, next, low⟩ :=
    cache.node holds.means.whole away new frozen
  have first : ViewStep p H H.room (s.ranges v) [(r 2 - 4448#64, 4448)] 0 m (s.ranges v) mid :=
    .beside (Since.changes all (List.forall_mem_singleton.mpr taken)) step.still
      (Since.changes (H := H) all (List.forall_mem_singleton.mpr taken)).room
  have both := first.trans next (List.forall_mem_singleton.mpr (.inl
    ⟨_, List.mem_append_right _ (.head _), by rw [z2]; exact part⟩))
  rw [Nat.zero_add] at both
  have lowM : Copy m mid v v 392 := changes_copy all (List.forall_mem_singleton.mpr
    (objectOff.mono_right (.head (by omega))))
  rw [z1]
  refine reached ⟨⟨frame.after frozen ?_ (top'.trans z2.symm) ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, free,
    rest, links, chunks, cache', entry, both, copy_trans low lowM⟩
  · refine next.copy (taken_part takenM (by region)) (List.forall_mem_append.mpr ⟨fun f mem =>
      ((offC f mem).mono (by region)).symm, List.forall_mem_singleton.mpr ?_⟩)
    rw [z2]
    region
  · exact fun i mem => kept' i (by revert i; decide)
  · exact (kept' 8 (by decide)).trans ((mine 8 (by decide)).trans u8)
  · exact (kept' 9 (by decide)).trans ((mine 9 (by decide)).trans u9)
  · exact (kept' 19 (by decide)).trans ((mine 19 (by decide)).trans u19)
  · exact (kept' 20 (by decide)).trans ((mine 20 (by decide)).trans u20)
  · exact (kept' 21 (by decide)).trans ((mine 21 (by decide)).trans u21)
  · exact (kept' 22 (by decide)).trans ((mine 22 (by decide)).trans u22)

/-- The function has added the new entry at `x`. -/
def FetchAdded (p : Permissions) (lib : Library) (H : Heap (Data p)) (B : CoinBase p H)
    (cell v : Word) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (o : OutPoint) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop :=
  FetchOpened p lib H cell v s o r u heap ∧ readLE heap (r 2 - 88#64) 8 = u 18 ∧
    ∃ z, CacheNew p H B v s w under G o (r 2 - 4448#64, 4448) m (u 18) z heap

set_option maxRecDepth 65536 in
/-- The function adds the node to the table. -/
theorem fetchInsert (site : FetchSite p lib H B v coins s w under G o k cell r m)
    (none : ∀ e ∈ s.entries, e.key ≠ o) (now : FetchNode p lib H cell v s o r m u heap) :
    Leads p lib ⟨coreRV64FetchCoinBase + 210#64, u, heap⟩ (Reached (coreRV64FetchCoinBase + 136#64)
      (FetchAdded p lib H B cell v s w under G o r m)) := by
  obtain ⟨stack, taken, off⟩ := site.near
  obtain ⟨⟨held, u8, u9, u19, u20, u21, u22⟩, free, rest, links, chunks, cache, entry, step, low⟩ :=
    now
  have code' := held.setting.code .fetchCoin
  have top := held.top
  have kept := held.kept
  have start := fun _ : Unit => held
  have offC : ∀ f ∈ s.ranges v, Apart (r 2 - 4448#64, 4448) f := fun f mem =>
    off f (List.mem_append_left _ mem)
  obtain ⟨takenH, offH⟩ := step.stays taken fun f mem => (offC f mem).symm
  rv_run code'
  refine leads_known (known := fun q => q 1 = coreRV64FetchCoinBase + 226#64 ∧
    q 2 = r 2 - 96#64 ∧ q 10 = v + 368#64 ∧ q 11 = BitVec.ofNat 64 (s.bucketOf o) ∧
    q 12 = outPointHash s.k0 s.k1 o ∧ q 13 = u 10 ∧ q 14 = 1#64 ∧
    Keeps [8, 9, 19, 20, 21, 22] q u ∧ Keeps fetchSame q u) ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro z ⟨z1, z2, z10, z11, z12, z13, z14, mine, same⟩
  refine leads_pause (known := fun out => Changes [(r 2 - 96#64, 24)] heap out) ?_ ?_
  · rv_fact
  rintro mid more
  have still : Frozen p heap mid := changes_frozen more (by simpa using by region)
  have frame : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r z mid :=
    (start ()).upper (n := 72) still (changes_copy more (List.forall_mem_singleton.mpr
      (by region))) (z2.trans top.symm) same
  generalize eq : s.allocated (u 10) free rest links chunks = t at cache entry step offH
  have slotPart : Part (r 2 - 96#64, 24) (r 2 - 4448#64, 4448) := by region
  have part : Part (r 2 - 96#64 - 4352#64, 4352) (r 2 - 4448#64, 4448) := by region
  have more' : Since H [] [(r 2 - 96#64, 24)] 0 heap mid := Since.changes (H := H) more
    (List.forall_mem_singleton.mpr (taken_part takenH slotPart))
  have slotOff : ∀ f ∈ t.ranges v, Apart (r 2 - 96#64, 24) f := fun f mem =>
    (offH f mem).symm.mono slotPart
  have cache' := cache.through (F := []) more'.plain (List.forall_mem_singleton.mpr slotOff)
  have extra : t.extra = [(Entry.blank (u 10) o).range] := eq ▸ rfl
  have lone : (Entry.blank (u 10) o).range ∈ t.cells :=
    CacheShape.lone_cell (List.mem_append_right _ (extra ▸ .head _))
  have entry' := entry.lone rfl (F := []) more'.plain (by simp) (by
    simpa using ((cache.pooled.off (CacheShape.cell_mem lone) fun f mem =>
      slotOff f (.tail _ (List.mem_append_left _ mem))).mono_right (part_slice (o := 8) (k := 112)
        (by omega))))
  have next : ViewStep p H H.room (t.ranges v) [(r 2 - 96#64, 24)] 0 heap (t.ranges v) mid :=
    .beside more' still more'.room
  have both := step.trans next (List.forall_mem_singleton.mpr (.inl
    ⟨_, List.mem_append_right _ (.head _), slotPart⟩))
  have lowM : Copy heap mid v v 392 := changes_copy more (List.forall_mem_singleton.mpr
    ((slotOff _ (.head _)).mono_right (.head (by omega))))
  have takenM := more'.plain.owned (F := []) takenH (by simp)
  obtain ⟨j, room, few⟩ := site.room
  rw [site.holds.cache.count_nat] at room
  rw [site.holds.cache.size_nat] at few
  have insert : InsertNodeSite p lib H v t (.blank (u 10) o) cell z mid := {
    setting := frame.setting
    link := by rw [z1]; decide
    stack := by rw [z2]; region
    stackTaken := by rw [z2]; exact taken_part takenM part
    cache := cache'
    off := fun f mem => by rw [z2]; exact (offH f mem).symm.mono part
    extra := extra
    entry := entry'
    blank := rfl
    plain := ⟨rfl, rfl⟩
    new := by rw [← eq]; exact none
    table := z10
    bucket := by rw [z11, ← eq]; rfl
    code := by rw [z12, ← eq]; rfl
    node := z13
    one := z14
    less := by
      rw [← eq]
      change s.entries.length < _
      omega
    room := ⟨j + B.cost + 1, by
      rw [← eq]
      refine both.through.room _ ?_
      have := B.room_heap room
      change H.room m (j + B.cost + 1 + reserve s.count + _)
      rwa [show j + B.cost + 1 + reserve s.count + (6 + 0) =
        j + (B.cost + 7) + reserve s.count by omega]⟩ }
  refine leads_handed (leads_insertNode insert) frame.setting.host.keep ?_
  rintro q out top' kept' keeps ⟨q10, y, c, new⟩ frozen
  rw [z2] at top' new
  have copy : Copy mid out (r 2 - 96#64) (r 2 - 96#64) 96 := by
    refine new.step.copy (taken_part takenM (by region)) (List.forall_mem_append.mpr
      ⟨fun f mem => ((offH f mem).symm.mono (by region)).symm, List.forall_mem_singleton.mpr ?_⟩)
    region
  have frame' : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r q out :=
    frame.after frozen copy (top'.trans z2.symm) fun i mem => kept' i (by revert i; decide)
  rw [← eq] at both new
  have added := site.holds.toCacheBelow.inserted (o := o) site.holds.cache both
    (copy_trans lowM low) (fun g mem => off g (List.mem_append_right _ mem)) part new frozen
  have w8 := (kept' 8 (by decide)).trans ((mine 8 (by decide)).trans u8)
  have w9 := (kept' 9 (by decide)).trans ((mine 9 (by decide)).trans u9)
  have w19 := (kept' 19 (by decide)).trans ((mine 19 (by decide)).trans u19)
  have w20 := (kept' 20 (by decide)).trans ((mine 20 (by decide)).trans u20)
  have w21 := (kept' 21 (by decide)).trans ((mine 21 (by decide)).trans u21)
  have w22 := (kept' 22 (by decide)).trans ((mine 22 (by decide)).trans u22)
  have start := fun _ : Unit => frame'
  have code' := frame'.setting.code .fetchCoin
  obtain ⟨takenO, offO⟩ := added.step.stays taken fun f mem => (off f mem).symm
  replace q10 : q 10 = u 10 := q10
  rw [z1]
  clear more more' next both lowM takenM new copy keeps insert
  rv_run code' 136
  refine leads_pause (known := fun fin => Changes [(r 2 - 96#64, 24)] out fin ∧
    readLE fin (r 2 - 88#64) 8 = u 10) ?_ ?_
  · refine ⟨?_, ?_⟩ <;> rv_fact
  rintro fin ⟨more, slot⟩
  have still : Frozen p out fin := changes_frozen more (by simpa using by region)
  have last := added.quiet more (taken_part takenO slotPart)
    (show Span p.writable (r 2 - 96#64) 24 by region)
    (fun f mem => (offO f mem).symm.mono slotPart) slotPart
  refine reached ⟨⟨(start ()).upper (n := 72) still (changes_copy more
    (List.forall_mem_singleton.mpr (by region))) ?_ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, y, ?_⟩
  rotate_right
  · rwa [show Btcd.RiscV.put _ _ _ 18 = u 10 by rv_fact]
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
