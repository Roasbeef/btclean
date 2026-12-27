import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolStep
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.LinkZone

/-!
# What the functions of the hash table change

The functions of the table write to the links of the entries, to the pointer of the first entry
and to the idle memory of the pool. This module shows that these ranges are apart from the
other parts of the cache.

Checked claims:

* `CacheAt.work_object`, `CacheAt.work_node`, `CacheAt.work_cell`, `CacheAt.work_outer`: the
  other words of the object, the contents of the entries, the other cells and the large blocks
  are apart from these ranges.
* `CacheAt.work_inside`: these ranges are parts of the cache.
* `CacheAt.zone`: the links do not overlap with a new array.
* `CacheAt.named`: the address of a node determines its outpoint.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v b : Word} {s : CacheShape} {e : Entry}
  {q c w : Word × Nat} {n : Nat} {m : Memory}

/-- The pointer of the first entry, the idle memory of the pool and the links. -/
def workOf (v : Word) (s : CacheShape) : List (Word × Nat) :=
  (v + 408#64, 8) :: (poolIdle s.pool s.free s.rest s.links ++ s.entries.map fun e => (e.node, 8))

/-- An entry is a cell. -/
theorem CacheShape.entry_cell (mem : e ∈ s.entries) : e.range ∈ s.cells := by
  simp only [cells, List.mem_append, List.mem_map]
  exact .inr (.inl ⟨e, mem, rfl⟩)

/-- A cell of the pool. -/
theorem CacheShape.cell_mem (mem : c ∈ s.cells) : c ∈ s.rest :: (s.free ++ s.cells) :=
  .tail _ (List.mem_append_right _ mem)

/-- A range that is apart from the object and from the pool is apart from the ranges that
change. -/
theorem CacheAt.work_outer (h : CacheAt p H v s m) (one : Apart q (v, 456))
    (two : ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f) : ∀ w ∈ workOf v s, Apart w q := by
  intro w mem
  simp only [workOf, List.mem_cons, List.mem_append, List.mem_map] at mem
  rcases mem with rfl | mem | ⟨e, mem, rfl⟩
  · exact (one.mono_right (part_slice (o := 408) (by omega))).symm
  · exact ((h.pooled.idle mem).2.2 q two).symm
  · exact ((h.pooled.off (CacheShape.range_mem mem) two).mono_right (.head (by omega))).symm

/-- The object without its pool is apart from the idle memory of the pool. -/
theorem CacheAt.idle_off (h : CacheAt p H v s m)
    (mem : q ∈ poolIdle s.pool s.free s.rest s.links) :
    Apart (v, 56) q ∧ Apart (v + 256#64, 200) q :=
  ⟨(h.pooled.idle mem).2.2 _ h.front_off, (h.pooled.idle mem).2.2 _ h.pool_off⟩

/-- The other words of the object do not change, apart from the pool. -/
theorem CacheAt.work_object (h : CacheAt p H v s m)
    (part : Part q (v, 56) ∨ Part q (v + 256#64, 152) ∨ Part q (v + 416#64, 40)) :
    ∀ w ∈ workOf v s, Apart w q := by
  intro w mem
  have whole : Part q (v, 456) := by
    rcases part with part | part | part
    · exact part.trans (.head (by omega))
    · exact part.trans (part_slice (o := 256) (by omega))
    · exact part.trans (part_slice (o := 416) (by omega))
  simp only [workOf, List.mem_cons, List.mem_append, List.mem_map] at mem
  rcases mem with rfl | mem | ⟨e, mem, rfl⟩
  · rcases part with part | part | part <;> exact Apart.mono_right (by region) part
  · have off := h.idle_off mem
    rcases part with part | part | part
    · exact off.1.symm.mono_right part
    · exact off.2.symm.mono_right (part.trans (.head (by omega)))
    · exact off.2.symm.mono_right (part.trans (table_slice (o := 416) (by omega)))
  · exact ((h.cell_off (CacheShape.range_mem mem)).mono_right
      (.head (by omega))).symm.mono_right whole

/-- Two cells in use do not overlap. -/
theorem CacheAt.cells_apart (h : CacheAt p H v s m) : s.cells.Pairwise Apart :=
  (List.pairwise_append.mp (List.pairwise_cons.mp h.pooled.apart).2).2.1

/-- The nodes have different addresses. -/
theorem CacheAt.nodes_once (h : CacheAt p H v s m) : s.nodes.Nodup := by
  have := (List.pairwise_append.mp (List.pairwise_append.mp h.cells_apart).2.1).1
  exact List.pairwise_map.mpr ((List.pairwise_map.mp this).imp fun gap =>
    apart_ne gap (by decide) (by decide))

/-- Two entries do not overlap. -/
theorem CacheAt.entries_apart (h : CacheAt p H v s m) {d : Entry} (one : e ∈ s.entries)
    (two : d ∈ s.entries) (ne : e.node ≠ d.node) : Apart e.range d.range := by
  have := (List.pairwise_append.mp (List.pairwise_append.mp h.cells_apart).2.1).1
  have sym : Std.Symm (α := Word × Nat) Apart := ⟨fun _ _ gap => gap.symm⟩
  exact this.forall (List.mem_map_of_mem one) (List.mem_map_of_mem two)
    fun eq => ne (congrArg Prod.fst eq)

/-- The contents of an entry do not change. -/
theorem CacheAt.work_node (h : CacheAt p H v s m) (mem : e ∈ s.entries)
    (part : Part q (e.node + 8#64, 112)) : ∀ w ∈ workOf v s, Apart w q := by
  intro w inside
  have whole : Part q e.range := part.trans (part_slice (o := 8) (by omega))
  simp only [workOf, List.mem_cons, List.mem_append, List.mem_map] at inside
  rcases inside with rfl | inside | ⟨d, inside, rfl⟩
  · exact ((h.cell_off (CacheShape.range_mem mem)).mono
      (part_slice (o := 408) (by omega))).mono_right whole
  · exact ((h.pooled.idle inside).2.1 _ (CacheShape.entry_cell mem)).symm.mono_right whole
  · by_cases eq : d.node = e.node
    · rw [eq]
      exact Apart.mono_right (by region) part
    · exact ((h.entries_apart inside mem eq).mono (.head (by omega))).mono_right whole

/-- The array of the pool and the extra cells do not change. -/
theorem CacheAt.work_cell (h : CacheAt p H v s m) (mem : c ∈ s.small ++ s.extra) :
    ∀ w ∈ workOf v s, Apart w c := by
  intro w inside
  have cell : c ∈ s.cells := by
    simp only [CacheShape.cells, List.mem_append] at mem ⊢
    tauto
  simp only [workOf, List.mem_cons, List.mem_append, List.mem_map] at inside
  rcases inside with rfl | inside | ⟨d, inside, rfl⟩
  · exact (h.cell_off (CacheShape.cell_mem cell)).mono
      (part_slice (o := 408) (by omega))
  · exact ((h.pooled.idle inside).2.1 _ cell).symm
  · have apart := List.pairwise_append.mp h.cells_apart
    refine Apart.mono ?_ (r := (d.node, 8)) (Part.head (n := 120) (by omega))
    rcases List.mem_append.mp mem with mem | mem
    · exact (apart.2.2 c mem d.range (List.mem_append_left _ (List.mem_map_of_mem inside))).symm
    · exact (List.pairwise_append.mp apart.2.1).2.2 _ (List.mem_map_of_mem inside) c mem

/-- The ranges that change are in use. -/
theorem CacheAt.work_taken (h : CacheAt p H v s m) : ∀ w ∈ workOf v s, H.Owned m w.1 w.2 := by
  intro w mem
  simp only [workOf, List.mem_cons, List.mem_append, List.mem_map] at mem
  rcases mem with rfl | mem | ⟨e, mem, rfl⟩
  · exact taken_part h.taken (part_slice (o := 408) (by omega))
  · exact (h.pooled.idle mem).1
  · exact taken_part (h.entries e mem).taken (.head (by omega))

/-- The cells of the pool are parts of the cache. -/
theorem CacheAt.cell_inside (h : CacheAt p H v s m) (mem : c ∈ s.rest :: (s.free ++ s.cells)) :
    ∃ f ∈ s.ranges v, Part c f := by
  obtain ⟨f, inside, piece⟩ := h.pooled.inside c mem
  refine ⟨f, .tail _ (List.mem_append_left _ ?_), piece.part⟩
  exact List.mem_append_right _ inside

/-- The ranges that change are parts of the cache. -/
theorem CacheAt.work_inside (h : CacheAt p H v s m) :
    ∀ w ∈ workOf v s, ∃ f ∈ s.ranges v, Part w f := by
  intro w mem
  simp only [workOf, List.mem_cons, List.mem_append, List.mem_map] at mem
  rcases mem with rfl | mem | ⟨e, mem, rfl⟩
  · exact ⟨_, .head _, part_slice (o := 408) (by omega)⟩
  · rw [poolIdle, ← List.cons_append, List.mem_append] at mem
    rcases mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨_, .head _, h.pool_part⟩
      · exact ⟨w, .tail _ (List.mem_append_left _ (List.mem_append_left _ mem)), .refl⟩
    · refine h.cell_inside ?_
      simp only [List.mem_cons, List.mem_append] at mem ⊢
      tauto
  · obtain ⟨f, inside, part⟩ := h.cell_inside (CacheShape.range_mem mem)
    exact ⟨f, inside, Part.trans (.head (by omega)) part⟩

/-- New memory for the table. It was idle memory of the pool, or it was not in use. -/
def Origin (H : Heap (Data p)) (s : CacheShape) (m : Memory) (q : Word × Nat) : Prop :=
  (∃ c ∈ poolIdle s.pool s.free s.rest s.links, Part q c) ∨ Unused H m q

/-- New memory is apart from memory in use. -/
theorem Origin.apart (h : Origin H s m c) (own : H.Owned m q.1 q.2)
    (off : ∀ w ∈ poolIdle s.pool s.free s.rest s.links, Apart w q) : Apart c q := by
  rcases h with ⟨w, mem, part⟩ | new
  · exact (off w mem).mono part
  · exact new.apart own

/-- The links of the entries, the pointer of the first entry and an array do not overlap. -/
theorem CacheAt.zone_beside (h : CacheAt p H v s m)
    (own : Owned p.readable p.writable 8 (b, 8 * n)) (first : Apart (v + 408#64, 8) (b, 8 * n))
    (off : ∀ e ∈ s.entries, Apart e.range (b, 8 * n)) (some : 0 < n) (few : n ≤ 2 ^ 25)
    (null : ¬p.readable 0#64) : LinkZone p (v + 408#64) b n s.nodes := by
  have object := h.object
  have low : Part (v + 408#64, 8) (v, 456) := by region
  have head (e : Entry) : Part (e.node, 8) e.range := .head (by omega)
  have words : ∀ y ∈ (v + 408#64) :: s.nodes, Owned p.readable p.writable 8 (y, 8) := by
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · region
    · obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
      have own := (h.entries e at_).own
      region
  refine ⟨words, fun y mem zero => null ?_, own, some, few, fun y mem => ?_, ?_⟩
  · have := (words y mem).read.2 0 (by omega)
    rwa [zero] at this
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact first
    · obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
      exact (off e at_).mono (head e)
  · refine List.pairwise_cons.mpr ⟨fun y mem => ?_, ?_⟩
    · obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
      exact ((h.cell_off (CacheShape.range_mem at_)).mono low).mono_right (head e)
    · refine List.Pairwise.imp_of_mem ?_ h.nodes_once
      intro y z one two ne
      obtain ⟨d, at1, rfl⟩ := List.mem_map.mp one
      obtain ⟨e, at2, rfl⟩ := List.mem_map.mp two
      exact ((h.entries_apart at1 at2 ne).mono (head d)).mono_right (head e)

/-- The same for a new array. -/
theorem CacheAt.zone (h : CacheAt p H v s m) (own : Owned p.readable p.writable 8 (b, 8 * n))
    (origin : Origin H s m (b, 8 * n)) (some : 0 < n) (few : n ≤ 2 ^ 25)
    (null : ¬p.readable 0#64) : LinkZone p (v + 408#64) b n s.nodes := by
  have low : Part (v + 408#64, 8) (v, 456) := part_slice (o := 408) (by omega)
  refine h.zone_beside own ?_ (fun e at_ => ?_) some few null
  · refine (origin.apart (q := (v + 408#64, 8)) (taken_part h.taken low) fun w mem => ?_).symm
    exact (h.idle_off mem).2.symm.mono_right (table_slice (o := 408) (by omega))
  · refine (origin.apart (q := e.range) (h.entries e at_).taken fun w inside => ?_).symm
    exact ((h.pooled.idle inside).2.1 _ (CacheShape.entry_cell at_)).symm

/-- The address of a node determines its outpoint. -/
theorem CacheAt.named (h : CacheAt p H v s m) :
    ∃ name : Word → OutPoint, ∀ e ∈ s.entries, name e.node = e.key := by
  have once := h.nodes_once
  unfold CacheShape.nodes at once
  generalize s.entries = es at once
  induction es with
  | nil => exact ⟨fun _ => ⟨⟨List.replicate 32 0, by simp⟩, 0⟩, by simp⟩
  | cons e es ih =>
    obtain ⟨out, once⟩ := List.nodup_cons.mp once
    obtain ⟨name, all⟩ := ih once
    refine ⟨fun x => if x = e.node then e.key else name x, fun d mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ite_eq_left rfl
    · exact (ite_eq_right fun eq : d.node = e.node =>
        out (eq ▸ List.mem_map_of_mem mem)).trans (all d mem)

end BtcLean.Impl.ISA.RV64.Chain
