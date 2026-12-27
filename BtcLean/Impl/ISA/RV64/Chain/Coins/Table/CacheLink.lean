import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheKept

/-!
# The memory for a new link in a coin cache

The function that links a node into the table writes the word of the first node, the number of
entries, the links of the nodes and the words of the buckets.

Checked claims:

* `CacheAt.row_zone`: the words with links and the array do not overlap.
* `CacheAt.link_zone`: these words do not overlap.
* `CacheAt.link_range`, `CacheAt.link_taken`, `CacheAt.link_inside`: they are parts of the cache.
* `CacheAt.link_pool`: the pool sees only changes of its cells.
* `CacheAt.link_body`, `CacheAt.link_words`: the contents of the new node and the other words of
  the object do not change.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v : Word} {s : CacheShape} {e d : Entry}
  {q : Word × Nat} {m : Memory}

/-- What the function may change apart from the stack. -/
def linkWork (v : Word) (s : CacheShape) (e : Entry) : List (Word × Nat) :=
  (v + 408#64, 16) :: (e.node, 8) :: (s.array, 8 * s.count) ::
    s.entries.map fun d => (d.node, 8)

/-- The place of the array of the buckets. -/
theorem CacheAt.array_case (h : CacheAt p H v s m) :
    (s.array, 8 * s.count) = (v + 440#64, 8) ∨ (s.array, 8 * s.count) ∈ s.small ∨
      (s.array, 8 * s.count) ∈ s.large := by
  rcases h.held with ⟨one, at_⟩ | ⟨more, few⟩ | ⟨many, -, -⟩
  · exact .inl (by rw [one, at_])
  · exact .inr (.inl (by simp [CacheShape.small, more, few]))
  · exact .inr (.inr (by simp [CacheShape.large, many]))

/-- The array is a range of the table. -/
theorem CacheAt.array_range (h : CacheAt p H v s m) : TableRange v s (s.array, 8 * s.count) := by
  rcases h.array_case with eq | mem | mem
  · rw [eq]
    exact .inl (by region)
  · exact .inr (.inr (.inr (.inl ⟨_, List.mem_append_left _ mem, .refl⟩)))
  · exact .inr (.inr (.inr (.inr (h.large_off mem))))

/-- The array is apart from the cells for the entries. -/
theorem CacheAt.array_cell (h : CacheAt p H v s m)
    (mem : q ∈ s.entries.map Entry.range ++ s.extra) :
    Apart (s.array, 8 * s.count) q := by
  have cell : q ∈ s.rest :: (s.free ++ s.cells) :=
    CacheShape.cell_mem (List.mem_append_right _ mem)
  rcases h.array_case with eq | at_ | at_
  · rw [eq]
    exact (h.pooled.off cell h.pool_off).mono (part_slice (o := 440) (by omega))
  · exact (List.pairwise_append.mp h.cells_apart).2.2 _ at_ q mem
  · exact h.pooled.off cell fun f inside =>
      h.large_off at_ f (.tail _ (List.mem_append_left _ inside))

/-- The array is a part of the cache. -/
theorem CacheAt.array_inside (h : CacheAt p H v s m) :
    ∃ f ∈ s.ranges v, Part (s.array, 8 * s.count) f := by
  rcases h.array_case with eq | mem | mem
  · rw [eq]
    exact ⟨_, .head _, part_slice (o := 440) (by omega)⟩
  · exact h.cell_inside (CacheShape.cell_mem (List.mem_append_left _ mem))
  · exact ⟨_, .tail _ (List.mem_append_right _ (List.mem_append_left _ mem)), .refl⟩

/-- The links of the entries and the array of the buckets do not overlap. -/
theorem CacheAt.row_zone (h : CacheAt p H v s m) (null : ¬p.readable 0#64) :
    LinkZone p (v + 408#64) s.array s.count s.nodes :=
  h.zone_beside h.owned (h.words_off.mono (part_slice (o := 408) (by omega)))
    (fun _ mem => (h.array_cell (List.mem_append_left _ (List.mem_map_of_mem mem))).symm)
    h.some h.few null

/-- The new node is apart from the entries. -/
theorem CacheAt.new_apart (h : CacheAt p H v s m) (lone : e.range ∈ s.extra)
    (mem : d ∈ s.entries) : Apart e.range d.range :=
  h.lone_apart (List.mem_append_right _ lone) mem

/-- The words for the links and for the buckets do not overlap. -/
theorem CacheAt.link_zone (h : CacheAt p H v s m)
    (own : Owned p.readable p.writable 8 (e.node, 120)) (lone : e.range ∈ s.extra)
    (null : ¬p.readable 0#64) :
    LinkZone p (v + 408#64) s.array s.count (e.node :: s.nodes) := by
  have object := h.object
  have low : Part (v + 408#64, 8) (v, 456) := by region
  have head (d : Entry) : Part (d.node, 8) d.range := .head (by omega)
  have cell (d : Entry) (mem : d.range ∈ s.entries.map Entry.range ++ s.extra) :
      Apart (v, 456) d.range :=
    h.pooled.off (CacheShape.cell_mem (List.mem_append_right _ mem)) h.pool_off
  have all (y : Word) (mem : y ∈ e.node :: s.nodes) : ∃ d : Entry, d.node = y ∧
      d.range ∈ s.entries.map Entry.range ++ s.extra ∧
      Owned p.readable p.writable 8 (d.node, 120) := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨e, rfl, List.mem_append_right _ lone, own⟩
    · obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
      exact ⟨d, rfl, List.mem_append_left _ (List.mem_map_of_mem at_), (h.entries d at_).own⟩
  have words : ∀ y ∈ (v + 408#64) :: e.node :: s.nodes,
      Owned p.readable p.writable 8 (y, 8) := by
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · region
    · obtain ⟨d, rfl, -, own⟩ := all y mem
      region
  refine ⟨words, fun y mem zero => null ?_, h.owned, h.some, h.few, fun y mem => ?_, ?_⟩
  · have := (words y mem).read.2 0 (by omega)
    rwa [zero] at this
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact h.words_off.mono (part_slice (o := 408) (by omega))
    · obtain ⟨d, rfl, at_, -⟩ := all y mem
      exact (h.array_cell at_).symm.mono (head d)
  · refine List.pairwise_cons.mpr ⟨fun y mem => ?_, List.pairwise_cons.mpr ⟨fun y mem => ?_, ?_⟩⟩
    · obtain ⟨d, rfl, at_, -⟩ := all y mem
      exact ((cell d at_).mono low).mono_right (head d)
    · obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
      exact ((h.new_apart lone at_).mono (head e)).mono_right (head d)
    · refine List.Pairwise.imp_of_mem ?_ h.nodes_once
      intro y z one two ne
      obtain ⟨d, at1, rfl⟩ := List.mem_map.mp one
      obtain ⟨g, at2, rfl⟩ := List.mem_map.mp two
      exact ((h.entries_apart at1 at2 ne).mono (head d)).mono_right (head g)

/-- The changes are changes of the table. -/
theorem CacheAt.link_range (h : CacheAt p H v s m) (lone : e.range ∈ s.extra) :
    ∀ q ∈ linkWork v s e, TableRange v s q := by
  simp only [linkWork, List.forall_mem_cons, List.mem_map]
  refine ⟨.inl (by region), .inr (.inr (.inr (.inl ⟨_, List.mem_append_right _ lone,
    .head (by omega)⟩))), h.array_range, ?_⟩
  rintro q ⟨d, mem, rfl⟩
  exact .inr (.inr (.inl ⟨d, mem, .refl⟩))

/-- They are in use. -/
theorem CacheAt.link_taken (h : CacheAt p H v s m) (own : H.Owned m e.node 120) :
    ∀ q ∈ linkWork v s e, H.Owned m q.1 q.2 := by
  simp only [linkWork, List.forall_mem_cons, List.mem_map]
  refine ⟨taken_part h.taken (part_slice (o := 408) (by omega)), taken_part own
    (.head (by omega)), h.array_taken, ?_⟩
  rintro q ⟨d, mem, rfl⟩
  exact taken_part (h.entries d mem).taken (.head (by omega))

/-- They are parts of the cache. -/
theorem CacheAt.link_inside (h : CacheAt p H v s m) (lone : e.range ∈ s.extra) :
    ∀ q ∈ linkWork v s e, ∃ f ∈ s.ranges v, Part q f := by
  simp only [linkWork, List.forall_mem_cons, List.mem_map]
  refine ⟨⟨_, .head _, part_slice (o := 408) (by omega)⟩, ?_, h.array_inside, ?_⟩
  · obtain ⟨f, inside, part⟩ := h.cell_inside (CacheShape.cell_mem (CacheShape.lone_cell
      (List.mem_append_right _ lone)))
    exact ⟨f, inside, Part.trans (.head (by omega)) part⟩
  · rintro q ⟨d, mem, rfl⟩
    obtain ⟨f, inside, part⟩ := h.cell_inside (CacheShape.range_mem mem)
    exact ⟨f, inside, Part.trans (.head (by omega)) part⟩

/-- The pool sees only changes of its cells. -/
theorem CacheAt.link_pool (h : CacheAt p H v s m) (lone : e.range ∈ s.extra) :
    ∀ q ∈ linkWork v s e, (∃ c ∈ s.cells, Part q c) ∨
      ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f := by
  simp only [linkWork, List.forall_mem_cons, List.mem_map]
  refine ⟨.inr fun f mem => (h.pool_off f mem).mono (part_slice (o := 408) (by omega)),
    .inl ⟨_, CacheShape.lone_cell (List.mem_append_right _ lone), .head (by omega)⟩, ?_, ?_⟩
  · rcases h.array_case with eq | mem | mem
    · rw [eq]
      exact .inr fun f mem => (h.pool_off f mem).mono (part_slice (o := 440) (by omega))
    · exact .inl ⟨_, CacheShape.lone_cell (List.mem_append_left _ mem), .refl⟩
    · exact .inr fun f inside => h.large_off mem f (.tail _ (List.mem_append_left _ inside))
  · rintro q ⟨d, mem, rfl⟩
    exact .inl ⟨_, CacheShape.entry_cell mem, .head (by omega)⟩

/-- The contents of the new node do not change. -/
theorem CacheAt.link_body (h : CacheAt p H v s m) (lone : e.range ∈ s.extra) :
    ∀ q ∈ linkWork v s e, Apart q (e.node + 8#64, 112) := by
  have body : Part (e.node + 8#64, 112) e.range := part_slice (o := 8) (by omega)
  simp only [linkWork, List.forall_mem_cons, List.mem_map]
  refine ⟨?_, by region, (h.array_cell (List.mem_append_right _ lone)).mono_right body, ?_⟩
  · exact ((h.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell
      (List.mem_append_right _ lone))) h.pool_off).mono
        (part_slice (o := 408) (by omega))).mono_right body
  · rintro q ⟨d, mem, rfl⟩
    exact ((h.new_apart lone mem).symm.mono (.head (by omega))).mono_right body

/-- The words of the object from 392 to 408 and the limit of the load do not change. -/
theorem CacheAt.link_words (h : CacheAt p H v s m) (lone : e.range ∈ s.extra)
    (part : Part q (v + 392#64, 16) ∨ Part q (v + 424#64, 16)) :
    ∀ w ∈ linkWork v s e, Apart w q := by
  have whole : Part q (v, 456) := part.elim
    (fun part => part.trans (part_slice (o := 392) (by omega)))
    fun part => part.trans (part_slice (o := 424) (by omega))
  have low : Part q (v, 440) := part.elim
    (fun part => part.trans (part_slice (o := 392) (by omega)))
    fun part => part.trans (part_slice (o := 424) (by omega))
  simp only [linkWork, List.forall_mem_cons, List.mem_map]
  refine ⟨?_, ?_, h.words_off.symm.mono_right low, ?_⟩
  · rcases part with part | part
    · exact Apart.mono_right (by region) part
    · exact Apart.mono_right (by region) part
  · exact ((h.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell
      (List.mem_append_right _ lone))) h.pool_off).symm.mono (.head (by omega))).mono_right whole
  · rintro q ⟨d, mem, rfl⟩
    exact ((h.pooled.off (CacheShape.range_mem mem) h.pool_off).symm.mono
      (.head (by omega))).mono_right whole

end BtcLean.Impl.ISA.RV64.Chain
