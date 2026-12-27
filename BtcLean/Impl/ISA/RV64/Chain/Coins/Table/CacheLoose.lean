import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheErase
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheRing

/-!
# The pointers of a coin cache

A function that takes an entry out of the lists changes pointers of the hash table and of the
ring, and words outside the cache. The other words of the cache keep their values.

Checked claims:

* `CacheAt.loose_object`, `CacheAt.loose_size`: words of the object.
* `CacheAt.loose_pool`: the object of the pool.
* `CacheAt.loose_node`: the flags and the coin of an entry.
* `CacheAt.loose_cut`: the pointers are among the ranges of `cutWork`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v y z : Word} {s : CacheShape} {e : Entry}
  {q c : Word × Nat} {m : Memory}

/-- A range outside the cache, a link of the hash table, its array or a pointer of the ring. -/
def LooseRange (v : Word) (s : CacheShape) (q : Word × Nat) : Prop :=
  (∀ f ∈ s.ranges v, Apart q f) ∨ (∃ y ∈ (v + 408#64) :: s.nodes, q = (y, 8)) ∨
    q = (s.array, 8 * s.count) ∨ ∃ z ∈ (v + 256#64) :: s.ring, Part q (z + 40#64, 16)

/-- The words of the object between the ring and the array. -/
theorem CacheAt.loose_object (h : CacheAt p H v s m) (loose : LooseRange v s q)
    (part : Part c (v + 312#64, 80)) : Apart q c := by
  have whole : Part c (v, 456) := part.trans (part_slice (o := 312) (by omega))
  rcases loose with off | ⟨y, mem, rfl⟩ | rfl | ⟨z, mem, here⟩
  · exact (off _ (.head _)).mono_right whole
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact Apart.mono_right (by region) part
    · obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
      exact ((h.node_object at_).symm.mono (.head (by omega))).mono_right whole
  · exact h.words_off.symm.mono_right (part.trans (part_slice (o := 312) (by omega)))
  · refine Apart.mono ?_ here
    rcases h.member_part mem with eq | ⟨d, at_, -, eq⟩ <;> rw [eq]
    · exact Apart.mono_right (by region) part
    · exact ((h.node_object at_).symm.mono (part_slice (o := 48) (by omega))).mono_right whole

/-- The number of entries. -/
theorem CacheAt.loose_size (h : CacheAt p H v s m) (loose : LooseRange v s q) :
    Apart q (v + 416#64, 8) := by
  have whole : Part (v + 416#64, 8) (v, 456) := part_slice (o := 416) (by omega)
  rcases loose with off | ⟨y, mem, rfl⟩ | rfl | ⟨z, mem, here⟩
  · exact (off _ (.head _)).mono_right whole
  · rcases List.mem_cons.mp mem with rfl | mem
    · region
    · obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
      exact ((h.node_object at_).symm.mono (.head (by omega))).mono_right whole
  · exact h.words_off.symm.mono_right (part_slice (o := 416) (by omega))
  · refine Apart.mono ?_ here
    rcases h.member_part mem with eq | ⟨d, at_, -, eq⟩ <;> rw [eq]
    · region
    · exact ((h.node_object at_).symm.mono (part_slice (o := 48) (by omega))).mono_right whole

/-- The object of the pool. -/
theorem CacheAt.loose_pool (h : CacheAt p H v s m) (loose : LooseRange v s q) :
    Apart q (s.pool, 200) := by
  have object := h.pool_off _ (.head _)
  have cell (c : Word × Nat) (mem : c ∈ s.cells) : Apart c (s.pool, 200) :=
    (h.pooled.idle (.head _)).2.1 c mem
  have node (d : Entry) (mem : d ∈ s.entries) := cell _ (CacheShape.entry_cell mem)
  rcases loose with off | ⟨y, mem, rfl⟩ | rfl | ⟨z, mem, here⟩
  · exact h.off_pool off _ (.head _)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact object.mono (table_slice (o := 408) (by omega))
    · obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
      exact (node d at_).mono (.head (by omega))
  · rcases h.array_case with eq | mem | mem
    · rw [eq]
      exact object.mono (table_slice (o := 440) (by omega))
    · exact cell _ (CacheShape.lone_cell (List.mem_append_left _ mem))
    · exact h.large_off mem _ (.tail _ (.head _))
  · refine Apart.mono ?_ here
    rcases h.member_part mem with eq | ⟨d, at_, -, eq⟩ <;> rw [eq]
    · exact object.mono (table_slice (o := 296) (by omega))
    · exact (node d at_).mono (part_slice (o := 48) (by omega))

/-- The flags and the coin of an entry. -/
theorem CacheAt.loose_node (h : CacheAt p H v s m) (loose : LooseRange v s q)
    (mem : e ∈ s.entries) (part : Part c (e.node + 64#64, 56)) : Apart q c := by
  have whole : Part c e.range := part.trans (part_slice (o := 64) (by omega))
  have object := (h.node_object mem).mono_right whole
  rcases loose with off | ⟨y, at_, rfl⟩ | rfl | ⟨z, at_, here⟩
  · exact (h.node_off mem off).mono_right whole
  · rcases List.mem_cons.mp at_ with rfl | at_
    · exact object.mono (part_slice (o := 408) (by omega))
    · obtain ⟨d, inside, rfl⟩ := List.mem_map.mp at_
      by_cases same : d.node = e.node
      · rw [same]
        exact Apart.mono_right (by region) part
      · exact ((h.entries_apart inside mem same).mono (.head (by omega))).mono_right whole
  · exact (h.array_cell (List.mem_append_left _ (List.mem_map_of_mem mem))).mono_right whole
  · refine Apart.mono ?_ here
    rcases h.member_part at_ with eq | ⟨d, inside, -, eq⟩ <;> rw [eq]
    · exact object.mono (part_slice (o := 296) (by omega))
    · by_cases same : d.node = e.node
      · rw [same]
        exact Apart.mono_right (by region) part
      · exact ((h.entries_apart inside mem same).mono
          (part_slice (o := 48) (by omega))).mono_right whole

/-- The pointers of the cache are among the ranges that the removal of an entry may change. -/
theorem CacheAt.loose_cut (h : CacheAt p H v s m)
    (loose : (∃ y ∈ (v + 408#64) :: s.nodes, q = (y, 8)) ∨ q = (s.array, 8 * s.count) ∨
      ∃ z ∈ (v + 256#64) :: s.ring, Part q (z + 40#64, 16)) : ∃ w ∈ cutWork v s, Part q w := by
  rcases loose with ⟨y, mem, rfl⟩ | rfl | ⟨z, mem, here⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨(v + 408#64, 16), by simp [cutWork], .head (by omega)⟩
    · obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
      exact ⟨(d.node, 8), by simp only [cutWork, List.mem_cons, List.mem_append, List.mem_map]
                             exact .inr (.inr (.inr (.inr (.inl ⟨d, at_, rfl⟩)))), .refl⟩
  · exact ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
  · rcases h.member_part mem with eq | ⟨d, at_, -, eq⟩ <;> rw [eq] at here
    · exact ⟨_, .head _, here⟩
    · refine ⟨(d.node + 48#64, 16), ?_, here⟩
      simp only [cutWork, List.mem_cons, List.mem_append, List.mem_map]
      exact .inr (.inr (.inr (.inr (.inr ⟨d, at_, rfl⟩))))

end BtcLean.Impl.ISA.RV64.Chain
