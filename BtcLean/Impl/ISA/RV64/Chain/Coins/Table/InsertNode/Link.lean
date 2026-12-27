import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Tied

/-!
# A new node in the list of a coin cache

Checked claims:

* `CacheAt.new_row`: the buckets of the table before the new entry.
* `InsertReady.tied`: the frame and the number of entries survive the writes for the new node.
* `insertUsed`: the node becomes the first one of its bucket.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell a : Word}
  {s z : CacheShape} {e d : Entry} {r u w : Nat → Word} {m heap out : Memory} {c : Nat}
  {q : Word × Nat} {S : List (Word × Nat)} {name : Word → OutPoint}

/-- The words for the links and the array of the buckets. -/
def linkCells (v : Word) (s : CacheShape) (e : Entry) : List (Word × Nat) :=
  (v + 408#64, 8) :: (e.node, 8) :: (s.array, 8 * s.count) ::
    s.entries.map fun d => (d.node, 8)

/-- A word with a link is one of these cells. -/
theorem link_cell {y : Word} (mem : y ∈ (v + 408#64) :: e.node :: s.nodes) :
    (y, 8) ∈ linkCells v s e := by
  simp only [linkCells, List.mem_cons, List.mem_map] at mem ⊢
  rcases mem with rfl | rfl | ⟨d, at_, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr ⟨d, at_, rfl⟩))

/-- The number of entries is apart from these cells. -/
theorem CacheAt.cells_size (h : CacheAt p H v s m) (lone : e.range ∈ s.extra) :
    ∀ q ∈ linkCells v s e, Apart q (v + 416#64, 8) := by
  have part : Part (v + 416#64, 8) (v, 456) := part_slice (o := 416) (by omega)
  simp only [linkCells, List.forall_mem_cons, List.mem_map]
  refine ⟨by region, ?_, h.words_off.symm.mono_right (part_slice (o := 416) (by omega)), ?_⟩
  · exact ((h.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell
      (List.mem_append_right _ lone))) h.pool_off).symm.mono (.head (by omega))).mono_right part
  · rintro q ⟨d, mem, rfl⟩
    exact ((h.pooled.off (CacheShape.range_mem mem) h.pool_off).symm.mono
      (.head (by omega))).mono_right part

/-- The cells are parts of the work of the function. -/
theorem link_work (mem : q ∈ linkCells v s e) : ∃ w ∈ linkWork v s e, Part q w := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, .head _, .head (by omega)⟩
  · exact ⟨q, .tail _ mem, .refl⟩

/-- The table before the new entry, with a name for each node. -/
theorem CacheAt.new_row (h : CacheAt p H v s m) (lone : e.range ∈ s.extra) :
    ∃ name : Word → OutPoint, name e.node = e.key ∧ (∀ d ∈ s.entries, name d.node = d.key) ∧
      RowAt m s.array (v + 408#64) s.count (fun y => s.bucketOf (name y)) s.nodes := by
  obtain ⟨name, named⟩ := h.named
  obtain ⟨slot, row, place⟩ := h.row
  have all (d : Entry) (mem : d ∈ s.entries) :
      (if d.node = e.node then e.key else name d.node) = d.key :=
    (ite_eq_right (apart_ne (h.new_apart lone mem) (by decide) (by decide)).symm).trans
      (named d mem)
  refine ⟨fun y => if y = e.node then e.key else name y, ite_eq_left rfl, all,
    row.sameSlots fun y mem => ?_⟩
  obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
  exact (place d at_).trans (congrArg s.bucketOf (all d at_).symm)

/-- The new entry is in the list. -/
theorem InsertReady.tied (site : InsertNodeSite p lib H v s e cell r m)
    (now : InsertReady p lib H cell v s e r m z c u heap)
    (changes : Changes ((r 2 - 4352#64, 4256) :: linkCells v z e) heap out)
    (named : name e.node = e.key ∧ ∀ d ∈ z.entries, name d.node = d.key)
    {ks : List Word} (order : ks.Perm (e.node :: z.nodes))
    (row : RowAt out z.array (v + 408#64) z.count (fun y => z.bucketOf (name y)) ks)
    (still : Frozen p heap out) (top : w 2 = u 2) (kept : Keeps insertSame w u)
    (w8 : w 8 = u 8) (w18 : w 18 = u 18) (w20 : w 20 = u 20) :
    InsertTied p lib H cell v s e r m z c heap w out := by
  have cache := now.cache
  have extra : z.extra = [e.range] := now.same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  have stack := site.stack
  have frame : Part (r 2 - 96#64, 96) (r 2 - 4352#64, 4352) := by region
  have gap : Apart (r 2 - 4352#64, 4256) (r 2 - 96#64, 96) := by region
  have object := cache.object
  have part : Part (v + 416#64, 8) (v, 456) := by region
  have off : ∀ f ∈ z.ranges v, Apart (r 2 - 4352#64, 4352) f := fun f mem =>
    (now.spread.apart site.stackTaken (fun g inside => (site.off g inside).symm) f mem).symm
  obtain ⟨es, order', rfl⟩ := perm_nodes (es := e :: z.entries) order
  refine
    { ready := ⟨u, now⟩
      changes := changes.parts (List.forall_mem_cons.mpr
        ⟨⟨_, .head _, .head (by omega)⟩, fun q mem => by
          obtain ⟨w, inside, part⟩ := link_work mem
          exact ⟨w, .tail _ inside, part⟩⟩)
      linked := ⟨es, order', _, row, fun d mem => ?_⟩
      size := (read_copied (changes_copy changes (List.forall_mem_cons.mpr
        ⟨((off _ (.head _)).mono (.head (by omega))).mono_right part,
          cache.cells_size lone⟩))).trans cache.size
      held := now.held.after still (changes_copy changes (List.forall_mem_cons.mpr
        ⟨gap, fun q mem => ?_⟩)) top kept
      u8 := w8.trans now.u8
      u18 := w18.trans now.u18
      u20 := w20.trans now.u20 }
  · rcases List.mem_cons.mp (order'.mem_iff.mp mem) with rfl | mem
    · exact congrArg _ named.1
    · exact congrArg _ (named.2 d mem)
  · obtain ⟨w, inside, one⟩ := link_work mem
    obtain ⟨f, inside, two⟩ := cache.link_inside lone w inside
    exact ((off f inside).symm.mono (one.trans two)).mono_right frame

set_option maxRecDepth 65536 in
/-- The bucket has other entries. -/
theorem insertUsed (site : InsertNodeSite p lib H v s e cell r m)
    (now : InsertReady p lib H cell v s e r m z c u heap)
    (word : u 14 = bucketWord heap z.array (z.bucketOf e.key)) (used : u 14 ≠ 0#64) :
    Leads p lib ⟨coreRV64InsertNodeBase + 86#64, u, heap⟩
      (Reached (coreRV64InsertNodeBase + 98#64) (InsertTied p lib H cell v s e r m z c heap)) := by
  have cache := now.cache
  have extra : z.extra = [e.range] := now.same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  obtain ⟨name, mine, others, row⟩ := cache.new_row lone
  have null := site.setting.host.null
  have zone := cache.link_zone now.entry.own lone null
  have lt := CacheShape.bucket_lt cache.some e.key
  generalize ha : u 14 = a at word used
  have word' : bucketWord heap z.array (z.bucketOf (name e.node)) = a := by rw [mine, ← word]
  have old := word ▸ row.word_mem (word ▸ used) lt
  have at_ : a ∈ (v + 408#64) :: e.node :: z.nodes := by
    simp only [List.mem_cons] at old ⊢
    tauto
  have other : a ≠ e.node := fun eq => by
    have once := zone.once
    rw [List.nodup_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp old with same | mem
    · exact once.1 (by simp [← same, eq])
    · exact once.2.1 (eq ▸ mem)
  have offAX := zone.two at_ (.tail _ (.head _)) other
  have place := zone.place lt
  have ownA := zone.own a at_
  have ownX := zone.own e.node (by simp)
  have offX := zone.away (y := e.node) (by simp) lt
  have offA := zone.away at_ lt
  have u15 := now.u15
  have u18 := now.u18
  have joined := fun out => row.joined (heap := out) zone
    (fun y => CacheShape.bucket_lt cache.some (name y)) word' used
  have finish := fun out w => now.tied (out := out) (w := w) (name := name) site
  have code' := now.held.setting.code .insertNode
  replace now := fun _ : Unit => now
  replace word := word.symm
  simp only [bucketWord] at word
  rv_run code' 98
  refine leads_pause (known := fun out => Changes [(e.node, 8), (a, 8)] heap out ∧
    readLE out e.node 8 = readLE heap a 8 ∧ readLE out a 8 = e.node) ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
  rintro out ⟨changes, link, first⟩
  obtain ⟨ks, order, row, -⟩ := joined out changes link first
  refine reached (finish out _ (changes.parts ?_) ⟨mine, others⟩ order row ?_ (by rv_fact) ?_
    (by rv_fact) (by rv_fact) (by rv_fact))
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨_, .tail _ (link_cell (by simp)), .refl⟩, ⟨_, .tail _ (link_cell at_), .refl⟩⟩
  · exact changes_frozen changes (by simpa using ⟨ownX.write, ownA.write⟩)
  · rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
