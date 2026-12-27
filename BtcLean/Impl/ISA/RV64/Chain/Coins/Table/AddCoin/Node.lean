import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Start
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheNew
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.Look

/-!
# The new node of `AddCoin`

`emplace` makes a node with the outpoint before it looks for an entry.

Checked claims:

* `storeNode`: the function gets a node with an entry without a coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {d cell : Word} {r u : Nat → Word} {m heap : Memory}

/-- The outpoint is not on the stack. -/
theorem StoreSite.pointOff (site : StoreSite p lib H B v coins s w under G o c d cell r m) :
    Apart (r 2 - 4480#64, 4480) (r 11, 36) :=
  site.still.elim (fixed_apart site.stack) fun both => both.2 _ (by simp)

/-- The outpoint is not in the pool. -/
theorem StoreSite.pointPool (site : StoreSite p lib H B v coins s w under G o c d cell r m) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart (r 11, 36) f := fun f mem => by
  rcases site.still with fixed | ⟨-, off⟩
  · have pooled := site.holds.cache.pooled
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fixed_apart pooled.object fixed).symm
    · exact (fixed_apart (pooled.blocks f mem).1 fixed).symm
  · exact (off f (by simp [CacheShape.ranges, mem])).symm

/-- The function has the node `x` for a new entry. The registers of the call were `r`. -/
def StoreNode (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (o : OutPoint) (r : Nat → Word) (m : Memory) (x : Word) (u : Nat → Word)
    (heap : Memory) : Prop :=
  StoreFrame p lib H cell v r u heap ∧ ∃ free rest links chunks,
    CacheAt p H v (s.allocated x free rest links chunks) heap ∧
      CacheEntryAt p H (.blank x o) heap ∧
      ViewStep p H H.room (s.ranges v) [(r 2 - 4480#64, 4480)] 6 m
        ((s.allocated x free rest links chunks).ranges v) heap ∧ Copy m heap v v 392

set_option maxRecDepth 65536 in
/-- The function makes the node. -/
theorem storeNode (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreOpened p lib H cell v r m u heap) :
    Leads p lib ⟨coreRV64AddCoinBase + 80#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 94#64)
      fun q out => StoreNode p lib H cell v s o r m (q 10) q out) := by
  obtain ⟨⟨held, u9, u18, u20, u22, u23⟩, changes⟩ := now
  have stack := site.stack
  have taken := site.stackTaken
  have off := site.off
  have code' := held.setting.code .addCoin
  have top := held.top
  have kept := held.kept
  have start := fun _ : Unit => held
  have object := site.holds.cache.object
  have objectOff := off _ (.head _)
  replace changes := fun _ : Unit => changes
  rv_run code'
  refine leads_known (known := fun q => q 1 = coreRV64AddCoinBase + 94#64 ∧
    q 2 = r 2 - 128#64 ∧ q 10 = v + 384#64 ∧ q 11 = r 2 - 128#64 ∧
    Keeps [9, 18, 20, 22, 23] q u ∧ Keeps storeSame q u) ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro z ⟨z1, z2, z10, z11, mine, same⟩
  refine leads_pause (known := fun out => Changes [(r 2 - 128#64, 24)] heap out ∧
    readLE out (r 2 - 128#64) 8 = r 11) ?_ ?_
  · refine ⟨?_, ?_⟩ <;> rv_fact
  rintro mid ⟨more, slot⟩
  have all : Changes [(r 2 - 4480#64, 4480)] m mid := by
    have changes := changes ()
    rv_fact
  obtain ⟨holds, step⟩ := site.holds.quiet all taken stack.write off
  have still : Frozen p heap mid := changes_frozen more (by simpa using by region)
  have frame : FrameHeld p lib H cell 128 104 storeSaves storeSame r z mid :=
    (start ()).upper (n := 104) still (changes_copy more (List.forall_mem_singleton.mpr
      (by region))) (z2.trans top.symm) same
  have cache := holds.cache
  have offC : ∀ f ∈ s.ranges v, Apart (r 2 - 4480#64, 4480) f := fun f mem =>
    off f (List.mem_append_left _ mem)
  have part : Part (r 2 - 128#64 - 4144#64, 4144) (r 2 - 4480#64, 4480) := by region
  have slotPart : Part (r 2 - 128#64, 8) (r 2 - 4480#64, 4480) := by region
  have inPool (f : Word × Nat) (mem : f ∈ poolParts s.pool s.links s.chunks) : f ∈ s.ranges v :=
    .tail _ (List.mem_append_left _ mem)
  have takenM := step.through.owned taken fun f mem => (off f mem).symm
  have still' := step.point site.point site.still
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
    two := by rw [z2]; exact site.pointOff.mono part
    room := ⟨j + 1, cacheRoom_heap (step.through.room _ room)⟩ }
  refine leads_handed (leads_allocateNode node) frame.setting.host.keep ?_
  intro q out top' kept' keeps new frozen
  rw [z2] at top'
  have away : ∀ f ∈ s.ranges v, Apart (z 2 - 4144#64, 4144) f := fun f mem => by
    rw [z2]
    exact (offC f mem).mono part
  obtain ⟨free, rest, links, chunks, cache', entry, next, low⟩ :=
    cache.node holds.means.whole away new frozen
  have first : ViewStep p H H.room (s.ranges v) [(r 2 - 4480#64, 4480)] 0 m (s.ranges v) mid :=
    .beside (Since.changes all (List.forall_mem_singleton.mpr taken)) step.still
      (Since.changes (H := H) all (List.forall_mem_singleton.mpr taken)).room
  have both := first.trans next (List.forall_mem_singleton.mpr (.inl
    ⟨_, List.mem_append_right _ (.head _), by rw [z2]; exact part⟩))
  rw [Nat.zero_add] at both
  have lowM : Copy m mid v v 392 := changes_copy all (List.forall_mem_singleton.mpr
    (objectOff.mono_right (.head (by omega))))
  have keep {i : Nat} (mem : i ∈ [9, 18, 20, 22, 23]) : q i = u i :=
    (kept' i (by revert i; decide)).trans (mine i mem)
  rw [z1]
  refine reached ⟨⟨frame.after frozen ?_ (top'.trans z2.symm) ?_, (keep (by decide)).trans u9,
    (keep (by decide)).trans u18, (keep (by decide)).trans u20, (keep (by decide)).trans u22,
    (keep (by decide)).trans u23⟩, free, rest, links, chunks, cache', entry, both,
    copy_trans low lowM⟩
  · refine next.copy (taken_part takenM (by region)) (List.forall_mem_append.mpr ⟨fun f mem =>
      ((offC f mem).mono (by region)).symm, List.forall_mem_singleton.mpr ?_⟩)
    rw [z2]
    region
  · exact fun i mem => kept' i (by revert i; decide)

end BtcLean.Impl.ISA.RV64.Chain
