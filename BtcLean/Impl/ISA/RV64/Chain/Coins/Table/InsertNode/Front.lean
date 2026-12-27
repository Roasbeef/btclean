import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Link

/-!
# A new node at the front of the list of a coin cache

The bucket of the new node is empty. The node becomes the first one of the list. If there was
another first node, then the word of its bucket gets the address of the new node.

Checked claims:

* `insertEmpty`: the node is in the list.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell a : Word}
  {s z : CacheShape} {e d : Entry} {r u w : Nat → Word} {m heap out : Memory} {c : Nat}
  {q : Word × Nat} {S : List (Word × Nat)} {name : Word → OutPoint}

/-- The list and the buckets after the writes for a node of an empty bucket. -/
private theorem InsertReady.front (site : InsertNodeSite p lib H v s e cell r m)
    (now : InsertReady p lib H cell v s e r m z c u heap)
    (named : name e.node = e.key ∧ ∀ d ∈ z.entries, name d.node = d.key)
    (row : RowAt heap z.array (v + 408#64) z.count (fun y => z.bucketOf (name y)) z.nodes)
    (empty : bucketWord heap z.array (z.bucketOf (name e.node)) = 0#64)
    (changes : Changes (placeCells (v + 408#64) z.array e.node (fun y => z.bucketOf (name y))
      z.nodes ++ [(r 2 - 192#64, 96)]) heap out)
    (link : readLE out e.node 8 = readLE heap (v + 408#64) 8)
    (first : readLE out (v + 408#64) 8 = e.node)
    (here : bucketWord out z.array (z.bucketOf (name e.node)) = v + 408#64)
    (head : ∀ y ∈ z.nodes.head?, bucketWord out z.array (z.bucketOf (name y)) = e.node)
    (top : w 2 = u 2) (kept : Keeps insertSame w u)
    (w8 : w 8 = u 8) (w18 : w 18 = u 18) (w20 : w 20 = u 20) :
    InsertTied p lib H cell v s e r m z c heap w out := by
  have cache := now.cache
  have extra : z.extra = [e.range] := now.same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  have zone := cache.link_zone now.entry.own lone site.setting.host.null
  have stack := site.stack
  have low : Part (r 2 - 192#64, 96) (r 2 - 4352#64, 4256) := by region
  have lower : Part (r 2 - 192#64, 96) (r 2 - 4352#64, 4352) := low.trans (.head (by omega))
  have inside (y : Word) : z.bucketOf (name y) < z.count :=
    CacheShape.bucket_lt cache.some (name y)
  have off : ∀ f ∈ z.ranges v, Apart (r 2 - 192#64, 96) f := fun f mem =>
    (now.spread.apart site.stackTaken (fun g inside => (site.off g inside).symm) f mem).symm.mono
      lower
  have away (q : Word × Nat) (mem : q ∈ linkCells v z e) : Apart (r 2 - 192#64, 96) q := by
    obtain ⟨w, inside, one⟩ := link_work mem
    obtain ⟨f, inside, two⟩ := cache.link_inside lone w inside
    exact (off f inside).mono_right (one.trans two)
  have array : (z.array, 8 * z.count) ∈ linkCells v z e := .tail _ (.tail _ (.head _))
  have row := row.placed_beside zone inside empty changes (List.forall_mem_singleton.mpr
    ⟨fun y mem => away _ (link_cell mem), away _ array⟩) link first here head
  have few := cache.few
  have bucket (y : Word) : ∃ w ∈ (r 2 - 4352#64, 4256) :: linkCells v z e,
      Part (bucketCell z.array (z.bucketOf (name y))) w :=
    ⟨_, .tail _ array, part_slice (by have := inside y; omega)⟩
  have parts : ∀ q ∈ placeCells (v + 408#64) z.array e.node (fun y => z.bucketOf (name y))
      z.nodes ++ [(r 2 - 192#64, 96)], ∃ w ∈ (r 2 - 4352#64, 4256) :: linkCells v z e,
        Part q w := by
    refine List.forall_mem_append.mpr ⟨?_, List.forall_mem_singleton.mpr ⟨_, .head _, low⟩⟩
    simp only [placeCells, List.forall_mem_cons, List.mem_map]
    refine ⟨⟨_, .tail _ (link_cell (by simp)), .refl⟩, ⟨_, .tail _ (link_cell (.head _)), .refl⟩,
      bucket e.node, ?_⟩
    rintro q ⟨y, -, rfl⟩
    exact bucket y
  refine now.tied site (changes.parts parts) named .rfl row (changes_frozen changes ?_) top kept w8
    w18 w20
  refine List.forall_mem_append.mpr ⟨?_, List.forall_mem_singleton.mpr (by
    show Span p.writable (r 2 - 192#64) 96
    region)⟩
  simp only [placeCells, List.forall_mem_cons, List.mem_map]
  refine ⟨(zone.own _ (by simp)).write, (zone.own _ (.head _)).write,
    (zone.place (inside _)).write, ?_⟩
  rintro q ⟨y, -, rfl⟩
  exact (zone.place (inside y)).write

set_option maxRecDepth 65536 in
/-- The entry is the first one of the list. The function loads its hash code and changes the word
of its bucket. -/
private theorem insert_lead {y : Entry} (site : InsertNodeSite p lib H v s e cell r m)
    (now : InsertReady p lib H cell v s e r m z c u heap) (mem : y ∈ z.entries)
    (changes : Changes [(e.node, 8), (v + 408#64, 8)] heap out) (still : Frozen p heap out)
    (link : readLE out e.node 8 = y.node) (first : readLE out (v + 408#64) 8 = e.node)
    (top : w 2 = u 2) (kept : Keeps [3, 4, 8, 9, 18, 19, 20, 22, 23, 24, 25, 26, 27] w u)
    (w12 : w 12 = y.node) (w15 : w 15 = u 15) (differ : z.bucketOf y.key ≠ z.bucketOf e.key) :
    Leads p lib ⟨coreRV64InsertNodeBase + 180#64, w, out⟩
      (Reached (coreRV64InsertNodeBase + 98#64) fun q fin =>
        Changes [(e.node, 8), (v + 408#64, 8), bucketCell z.array (z.bucketOf e.key),
          bucketCell z.array (z.bucketOf y.key), (r 2 - 192#64, 96)] heap fin ∧
        readLE fin e.node 8 = y.node ∧ readLE fin (v + 408#64) 8 = e.node ∧
        bucketWord fin z.array (z.bucketOf e.key) = v + 408#64 ∧
        bucketWord fin z.array (z.bucketOf y.key) = e.node ∧
        q 2 = u 2 ∧ Keeps [3, 4, 8, 18, 20, 22, 23, 24, 25, 26, 27] q u) := by
  have cache := now.cache
  have extra : z.extra = [e.range] := now.same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  have zone := cache.link_zone now.entry.own lone site.setting.host.null
  have stack := site.stack
  have entry := cache.entries y mem
  have own := entry.own
  have object := cache.object
  have memX : e.node ∈ (v + 408#64) :: e.node :: z.nodes := .tail _ (.head _)
  have memL : v + 408#64 ∈ (v + 408#64) :: e.node :: z.nodes := .head _
  have ltX := CacheShape.bucket_lt cache.some e.key
  have ltY := CacheShape.bucket_lt cache.some y.key
  have placeX := zone.place ltX
  have placeY := zone.place ltY
  have offX := zone.away memX ltX
  have offX2 := zone.away memX ltY
  have offL := zone.away memL ltX
  have offL2 := zone.away memL ltY
  have gap := zone.between differ ltY ltX
  have few := cache.few
  have bucket_part {i : Nat} (lt : i < z.count) :
      Part (bucketCell z.array i) (z.array, 8 * z.count) := part_slice (by omega)
  have offYX : Apart (e.node, 8) (y.node, 120) :=
    (cache.new_apart lone mem).mono (.head (by omega))
  have offYL : Apart (v + 408#64, 8) (y.node, 120) :=
    (cache.pooled.off (CacheShape.range_mem mem) cache.pool_off).mono
      (part_slice (o := 408) (by omega))
  have offXV : Apart (e.node, 8) (v, 456) :=
    (cache.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell
      (List.mem_append_right _ lone))) cache.pool_off).symm.mono (.head (by omega))
  have low : Part (r 2 - 192#64, 96) (r 2 - 4352#64, 4352) := by region
  have off : ∀ f ∈ z.ranges v, Apart (r 2 - 192#64, 96) f := fun f mem =>
    (now.spread.apart site.stackTaken (fun g inside => (site.off g inside).symm) f mem).symm.mono
      low
  have offV := off _ (.head _)
  have offY : Apart (r 2 - 192#64, 96) (y.node, 120) := cache.node_off mem off
  have offE : Apart (r 2 - 192#64, 96) (e.node, 120) :=
    cache.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell (List.mem_append_right _ lone)))
      fun f inside => off f (.tail _ (List.mem_append_left _ inside))
  have offB := (cache.array_off off).mono_right (bucket_part ltX)
  have offB2 := (cache.array_off off).mono_right (bucket_part ltY)
  have key : OutPointAt p (y.node + 8#64) y.key out := by
    have part : Part (y.node + 8#64, 36) (y.node, 120) := by region
    exact entry.key.copied (changes_copy changes (by
      simpa using ⟨offYX.mono_right part, offYL.mono_right part⟩))
  have k0 : readLE out (v + 368#64) 8 = z.k0 := Eq.trans (by rv_fact) cache.k0
  have k1 : readLE out (v + 376#64) 8 = z.k1 := Eq.trans (by rv_fact) cache.k1
  have array : readLE out (v + 392#64) 8 = z.array := Eq.trans (by rv_fact) cache.array
  have count : readLE out (v + 400#64) 8 = BitVec.ofNat 64 z.count :=
    Eq.trans (by rv_fact) cache.count
  have setting := now.held.setting.frozen still
  have u2 := now.held.top
  have u8 := now.u8
  have u9 := now.u9
  have u15 := now.u15
  have u18 := now.u18
  have u19 := now.u19
  have rem := bucket_rem cache y.key
  have index := shift_three (z.bucketOf y.key)
  obtain ⟨-, -, -, guard, guardFixed, keep, -⟩ := id setting.host
  have code' := setting.code .insertNode
  replace changes := fun _ : Unit => changes
  clear now cache zone still
  rv_run code'
  rv_call (leads_keyHash (o := y.key) setting) with q fin after answer
  rename_i still top
  rv_run code' 204
  rw [rem]
  rv_run code' 210
  rw [index]
  rv_run code' 98
  refine leads_pause (known := fun last => Changes [bucketCell z.array (z.bucketOf e.key),
    bucketCell z.array (z.bucketOf y.key), (r 2 - 192#64, 96)] out last ∧
    readLE last e.node 8 = y.node ∧ readLE last (v + 408#64) 8 = e.node ∧
    bucketWord last z.array (z.bucketOf e.key) = v + 408#64 ∧
    bucketWord last z.array (z.bucketOf y.key) = e.node) ?_ ?_
  · simp only [bucketWord, bucketCell]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
    all_goals simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
  rintro last ⟨more, link, first, here, head⟩
  refine reached ⟨?_, link, first, here, head, by rv_fact, ?_⟩
  · exact ((changes ()).mono (by simp)).trans (more.mono (by simp))
  · rv_keeps

set_option maxRecDepth 65536 in
/-- The bucket has no entry. -/
theorem insertEmpty (site : InsertNodeSite p lib H v s e cell r m)
    (now : InsertReady p lib H cell v s e r m z c u heap)
    (empty : bucketWord heap z.array (z.bucketOf e.key) = 0#64) :
    Leads p lib ⟨coreRV64InsertNodeBase + 164#64, u, heap⟩
      (Reached (coreRV64InsertNodeBase + 98#64) (InsertTied p lib H cell v s e r m z c heap)) := by
  have cache := now.cache
  have extra : z.extra = [e.range] := now.same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  obtain ⟨name, mine, others, row⟩ := cache.new_row lone
  have zone := cache.link_zone now.entry.own lone site.setting.host.null
  have lt := CacheShape.bucket_lt cache.some e.key
  have place := zone.place lt
  have ownX := zone.own e.node (by simp)
  have ownL := zone.own _ (.head _)
  have offX := zone.away (y := e.node) (by simp) lt
  have offL := zone.away (.head _) lt
  have offLX := zone.two (.head _) (.tail _ (.head _)) fun eq =>
    (List.nodup_cons.mp zone.once).1 (eq ▸ .head _)
  have u8 := now.u8
  have u15 := now.u15
  have u18 := now.u18
  have chain := row.chain
  have finish := fun out w => now.front (out := out) (w := w) site ⟨mine, others⟩ row (mine ▸ empty)
  have lead := fun y w out => insert_lead (y := y) (w := w) (out := out) site now
  have live (y : Entry) (mem : y ∈ z.entries) : y.node ≠ 0#64 :=
    zone.live _ (.tail _ (.tail _ (List.mem_map_of_mem mem)))
  have code' := now.held.setting.code .insertNode
  have start := fun (fin : Memory) (still : Frozen p heap fin) => now.held.setting.frozen still
  replace now := fun _ : Unit => now
  cases order : z.entries with
  | nil =>
    simp only [CacheShape.nodes, order, List.map_nil] at chain finish
    have head : readLE heap (v + 408#64) 8 = 0#64 := chain
    rv_run code' 98
    rv_run code' 98
    refine leads_pause (known := fun out => Changes [(e.node, 8), (v + 408#64, 8),
      bucketCell z.array (z.bucketOf e.key)] heap out ∧ readLE out e.node 8 = 0#64 ∧
      readLE out (v + 408#64) 8 = e.node ∧
      bucketWord out z.array (z.bucketOf e.key) = v + 408#64) ?_ ?_
    · simp only [bucketWord, bucketCell]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rv_fact
      all_goals simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
    rintro out ⟨changes, link, first, here⟩
    refine reached (finish out _ (changes.mono ?_) (link.trans head.symm) first (mine ▸ here)
      (by simp) (by rv_fact) ?_ (by rv_fact) (by rv_fact) (by rv_fact))
    · simp [placeCells, mine]
    · rv_keeps
  | cons y ys =>
    simp only [CacheShape.nodes, order, List.map_cons] at chain finish
    have head : readLE heap (v + 408#64) 8 = y.node := chain.1
    have some := live y (order ▸ .head _)
    rv_run code' 98
    refine leads_branch (fun no => absurd no some) fun _ => ?_
    have inside : y ∈ z.entries := order ▸ .head _
    have nameY := others y inside
    have led := row.leader (a := y.node) (by simp [CacheShape.nodes, order])
    simp only [nameY] at led
    have differ : z.bucketOf y.key ≠ z.bucketOf e.key := fun eq =>
      zone.live _ (.head _) (led.symm.trans ((congrArg _ eq).trans empty))
    refine leads_pause (known := fun out => Changes [(e.node, 8), (v + 408#64, 8)] heap out ∧
      readLE out e.node 8 = y.node ∧ readLE out (v + 408#64) 8 = e.node) ?_ ?_
    · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
    rintro out ⟨changes, link, first⟩
    have still : Frozen p heap out :=
      changes_frozen changes (by simpa using ⟨ownX.write, ownL.write⟩)
    refine (lead y _ out inside changes still link first (by rv_fact) (by rv_keeps) (by rv_fact)
      (by rv_fact) differ).bind fun t hold => ?_
    obtain ⟨at_, changes, link, first, here, front, top, kept⟩ := hold
    obtain ⟨_, q, fin⟩ := t
    subst at_
    refine reached (finish fin q (changes.mono ?_) (link.trans head.symm) first (mine ▸ here)
      ?_ top (keeps_fewer kept (by decide)) (kept 8 (by decide)) (kept 18 (by decide))
      (kept 20 (by decide)))
    · simp [placeCells, mine, nameY]
    · simpa [nameY] using front

end BtcLean.Impl.ISA.RV64.Chain
