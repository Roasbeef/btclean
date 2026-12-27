import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheWork

/-!
# What the functions of the hash table leave alone

A function of the table changes the last 64 bytes of the object, the links of the entries, the
idle memory of the pool and the cells that hold no entry. The contents of the entries and the
other words of the object keep their values.

Checked claims:

* `CacheAt.kept_object`, `CacheAt.kept_node`, `CacheAt.kept_block`: these ranges are apart from
  the changes.
* `CacheAt.kept_entry`: an entry survives.
* `CacheAt.kept_ring`: the ring of the changed entries survives.
* `CacheAt.ranges_new`: the ranges of the cache do not overlap after a step of the table.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v b : Word} {s : CacheShape} {e : Entry}
  {q c w : Word × Nat} {F T : List (Word × Nat)} {R : Memory → Nat → Prop} {k n : Nat}
  {m heap : Memory}

/-- A range that a function of the table may change. -/
def TableRange (v : Word) (s : CacheShape) (q : Word × Nat) : Prop :=
  Part q (v + 392#64, 64) ∨ (∃ c ∈ poolIdle s.pool s.free s.rest s.links, Part q c) ∨
    (∃ e ∈ s.entries, Part q (e.node, 8)) ∨ (∃ c ∈ s.small ++ s.extra, Part q c) ∨
    ∀ f ∈ (v, 456) :: (poolParts s.pool s.links s.chunks ++ s.entries.flatMap Entry.blocks),
      Apart q f

/-- The ranges of the work of a function are such ranges. -/
theorem work_range (mem : q ∈ workOf v s) : TableRange v s q := by
  simp only [workOf, List.mem_cons, List.mem_append, List.mem_map] at mem
  rcases mem with rfl | mem | ⟨e, mem, rfl⟩
  · exact .inl (by region)
  · exact .inr (.inl ⟨q, mem, .refl⟩)
  · exact .inr (.inr (.inl ⟨e, mem, .refl⟩))

/-- The cells that hold no entry are apart from the entries. -/
theorem CacheAt.lone_apart (h : CacheAt p H v s m) (mem : c ∈ s.small ++ s.extra)
    (inside : e ∈ s.entries) : Apart c e.range := by
  have apart := List.pairwise_append.mp h.cells_apart
  rcases List.mem_append.mp mem with mem | mem
  · exact apart.2.2 c mem _ (List.mem_append_left _ (List.mem_map_of_mem inside))
  · exact ((List.pairwise_append.mp apart.2.1).2.2 _ (List.mem_map_of_mem inside) c mem).symm

/-- The cells that hold no entry are cells. -/
theorem CacheShape.lone_cell (mem : c ∈ s.small ++ s.extra) : c ∈ s.cells := by
  simp only [CacheShape.cells, List.mem_append] at mem ⊢
  tauto

/-- The other words of the object. -/
theorem CacheAt.kept_object (h : CacheAt p H v s m) (range : TableRange v s q)
    (part : Part c (v, 392)) : Apart q c := by
  have whole : Part c (v, 456) := part.trans (.head (by omega))
  rcases range with here | ⟨d, mem, here⟩ | ⟨e, mem, here⟩ | ⟨d, mem, here⟩ | off
  · refine Apart.mono ?_ here
    exact Apart.mono_right (by region) part
  · exact (((h.pooled.idle mem).2.2 _ h.pool_off).symm.mono here).mono_right whole
  · exact ((h.pooled.off (CacheShape.range_mem mem) h.pool_off).symm.mono
      (here.trans (.head (by omega)))).mono_right whole
  · exact ((h.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell mem)) h.pool_off).symm.mono
      here).mono_right whole
  · exact (off _ (.head _)).mono_right whole

/-- The contents of an entry. -/
theorem CacheAt.kept_node (h : CacheAt p H v s m) (range : TableRange v s q)
    (mem : e ∈ s.entries) (part : Part c (e.node + 8#64, 112)) : Apart q c := by
  have whole : Part c e.range := part.trans (part_slice (o := 8) (by omega))
  rcases range with here | ⟨d, at_, here⟩ | ⟨d, at_, here⟩ | ⟨d, at_, here⟩ | off
  · exact ((h.pooled.off (CacheShape.range_mem mem) h.pool_off).mono
      (here.trans (part_slice (o := 392) (by omega)))).mono_right whole
  · exact (((h.pooled.idle at_).2.1 _ (CacheShape.entry_cell mem)).symm.mono here).mono_right whole
  · by_cases eq : d.node = e.node
    · rw [eq] at here
      exact (Apart.mono (by region) here).mono_right part
    · exact ((h.entries_apart at_ mem eq).mono (here.trans (.head (by omega)))).mono_right whole
  · exact ((h.lone_apart at_ mem).mono here).mono_right whole
  · exact (h.pooled.off (CacheShape.range_mem mem) fun f inside =>
      off f (.tail _ (List.mem_append_left _ inside))).mono_right whole

/-- A script is apart from the object and from the pool. -/
theorem CacheAt.script_off (h : CacheAt p H v s m) (mem : e ∈ s.entries) (inside : c ∈ e.blocks) :
    ∀ f ∈ (v, 456) :: (poolParts s.pool s.links s.chunks ++ s.large), Apart f c := by
  have at_ : c ∈ s.entries.flatMap Entry.blocks := List.mem_flatMap.mpr ⟨e, mem, inside⟩
  have apart := h.apart
  rw [CacheShape.ranges, ← List.append_assoc, ← List.cons_append, List.pairwise_append] at apart
  exact fun f mem => apart.2.2 f mem c at_

/-- A large array is apart from the other parts of the cache. -/
theorem CacheAt.large_off (h : CacheAt p H v s m) (mem : q ∈ s.large) :
    ∀ f ∈ (v, 456) :: (poolParts s.pool s.links s.chunks ++ s.entries.flatMap Entry.blocks),
      Apart q f := by
  have apart := List.pairwise_append.mp (List.pairwise_cons.mp h.apart).2
  intro f inside
  rcases List.mem_cons.mp inside with rfl | inside
  · exact (h.object_off q (List.mem_append_right _ (List.mem_append_left _ mem))).symm
  rcases List.mem_append.mp inside with inside | inside
  · exact (apart.2.2 f inside q (List.mem_append_left _ mem)).symm
  · exact (List.pairwise_append.mp apart.2.1).2.2 q mem f inside

/-- The scripts do not change. -/
theorem CacheAt.kept_block (h : CacheAt p H v s m) (range : TableRange v s q)
    (mem : e ∈ s.entries) (inside : c ∈ e.blocks) : Apart q c := by
  have off := h.script_off mem inside
  have pool : ∀ f ∈ poolParts s.pool s.links s.chunks, Apart c f := fun f at_ =>
    (off f (.tail _ (List.mem_append_left _ at_))).symm
  rcases range with here | ⟨d, at_, here⟩ | ⟨d, at_, here⟩ | ⟨d, at_, here⟩ | away
  · exact (off _ (.head _)).mono (here.trans (part_slice (o := 392) (by omega)))
  · exact ((h.pooled.idle at_).2.2 _ pool).symm.mono here
  · exact (h.pooled.off (CacheShape.range_mem at_) pool).symm.mono
      (here.trans (.head (by omega)))
  · exact (h.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell at_)) pool).symm.mono here
  · exact away c (.tail _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, mem, inside⟩)))

/-- An entry survives a step of the table. -/
theorem CacheAt.kept_entry (h : CacheAt p H v s m) (step : Through H R F T k m heap)
    (range : ∀ q ∈ F ++ T, TableRange v s q)
    (gone : ∀ f ∈ F, ∀ g ∈ (v, 456) :: poolParts s.pool s.links s.chunks, Apart f g)
    (mem : e ∈ s.entries) : CacheEntryAt p H e heap := by
  have entry := h.entries e mem
  refine entry.through step (step.owned entry.taken fun f inside =>
    h.pooled.off (CacheShape.range_mem mem) fun g at_ => gone f inside g (.tail _ at_))
    fun b part q inside => ?_
  simp only [Entry.body, List.mem_cons] at part
  rcases part with rfl | rfl | part
  · exact h.kept_node (range q inside) mem (.head (by omega))
  · exact h.kept_node (range q inside) mem (by region)
  · exact h.kept_block (range q inside) mem part

/-- The words of the object that a step of the table leaves alone. -/
theorem CacheAt.kept_word (h : CacheAt p H v s m) (step : Through H R F T k m heap)
    (range : ∀ q ∈ F ++ T, TableRange v s q) {o n : Nat} (fit : o + n ≤ 392) :
    readLE heap (v + BitVec.ofNat 64 o) n = readLE m (v + BitVec.ofNat 64 o) n := by
  have whole : Part (v + BitVec.ofNat 64 o, n) (v, 456) := part_slice (by omega)
  exact read_copied (step.copy (taken_part h.taken whole) fun q mem =>
    h.kept_object (range q mem) (part_slice fit))

/-- The ring of the changed entries survives a step of the table. -/
theorem CacheAt.kept_ring (h : CacheAt p H v s m) (step : Through H R F T k m heap)
    (range : ∀ q ∈ F ++ T, TableRange v s q) : Links heap (v + 256#64) s.ring (v + 256#64) := by
  have member (q : Word) (mem : q ∈ s.ring) : Copy m heap (q + 40#64) (q + 40#64) 16 := by
    obtain ⟨e, inside, -, rfl⟩ := (h.ringed q).mp mem
    have part : Part (e.node + 8#64 + 40#64, 16) (e.node + 8#64, 112) := by region
    exact step.copy (taken_part (h.entries e inside).taken (part.trans (part_slice (o := 8)
      (by omega)))) fun q mem => h.kept_node (range q mem) inside part
  refine h.ring.same (fun x mem => ?_) fun x mem => ?_
  · rcases List.mem_cons.mp mem with rfl | mem
    · have := h.kept_word step range (o := 304) (n := 8) (by omega)
      simpa only [nextLink, BitVec.add_assoc, addLiterals] using this
    · have := copy_slice (member x mem) (o := 8) (k := 8) (by omega)
      rw [BitVec.add_assoc] at this
      exact read_copied this
  · rcases List.mem_append.mp mem with mem | mem
    · exact read_copied (copy_head (member x mem) (by omega))
    · rw [List.mem_singleton.mp mem]
      have := h.kept_word step range (o := 296) (n := 8) (by omega)
      simpa only [lastLink, BitVec.add_assoc, addLiterals] using this

/-- The memory of a script is in use. -/
theorem CacheAt.script_taken (h : CacheAt p H v s m) (mem : e ∈ s.entries)
    (inside : c ∈ e.blocks) : H.Owned m c.1 c.2 := by
  obtain ⟨coin, some, long, rfl⟩ := Entry.block_mem inside
  have at_ := (h.entries e mem).coin
  unfold EntryCoin at at_
  rw [some] at at_
  rcases at_.script.place with ⟨short, -⟩ | ⟨-, -, -, live⟩
  · omega
  · exact H.inside _ _ _ live

/-- The ranges of the cache with other blocks for its pool and for its array. -/
theorem CacheAt.ranges_new {s' : CacheShape} (h : CacheAt p H v s m)
    (blocks : (s'.entries.flatMap Entry.blocks).Perm (s.entries.flatMap Entry.blocks))
    (parts : (poolParts s'.pool s'.links s'.chunks).Pairwise Apart)
    (spread : Spread H m (poolParts s.pool s.links s.chunks)
      (poolParts s'.pool s'.links s'.chunks))
    (large : ∀ c ∈ s'.large, ∀ f ∈ (v, 456) :: (poolParts s'.pool s'.links s'.chunks ++
      s.entries.flatMap Entry.blocks), Apart f c) : (s'.ranges v).Pairwise Apart := by
  have old := h.object_off
  have pool := h.pool_off
  have all := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_cons.mp h.apart).2).2.1).2.1
  refine List.pairwise_cons.mpr ⟨fun f mem => ?_, List.pairwise_append.mpr ⟨parts,
    List.pairwise_append.mpr ⟨?_, (blocks.pairwise_iff fun gap => gap.symm).mpr all,
      fun f one g two => ?_⟩, fun f one g two => ?_⟩⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact (spread.apart h.taken (fun g at_ => (pool g at_).symm) f mem).symm
    rcases List.mem_append.mp mem with mem | mem
    · exact large f mem _ (.head _)
    · exact old f (List.mem_append_right _ (List.mem_append_right _ (blocks.mem_iff.mp mem)))
  · unfold CacheShape.large
    split
    · exact List.pairwise_singleton _ _
    · exact .nil
  · exact (large f one g (.tail _ (List.mem_append_right _ (blocks.mem_iff.mp two)))).symm
  · rcases List.mem_append.mp two with two | two
    · exact large g two f (.tail _ (List.mem_append_left _ one))
    · obtain ⟨e, mem, inside⟩ := List.mem_flatMap.mp (blocks.mem_iff.mp two)
      exact spread.apart (h.script_taken mem inside) (fun k at_ => h.script_off mem inside k
        (.tail _ (List.mem_append_left _ at_))) f one

end BtcLean.Impl.ISA.RV64.Chain
