import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheRenew

/-!
# A coin cache with a cell for a new entry

The function that adds an entry takes a cell from the memory pool first. The cell belongs to the
cache then, but no entry is in it.

Checked claims:

* `CacheAt.allocated`: the cache is complete after the request.
* `CacheShape.allocated_spread`: its new ranges were not in use.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v x : Word} {s : CacheShape} {e : Entry}
  {free : List (Word × Nat)} {q c rest : Word × Nat} {links chunks : List (Word × Nat)} {k : Nat}
  {m heap : Memory}

/-- The parts of a cache with one more cell at `x`. -/
def CacheShape.allocated (s : CacheShape) (x : Word) (free : List (Word × Nat))
    (rest : Word × Nat) (links chunks : List (Word × Nat)) : CacheShape :=
  { s with extra := [(x, 120)], free := free, rest := rest, links := links, chunks := chunks }

/-- The request changes only ranges of the table. -/
theorem CacheAt.idle_range (h : CacheAt p H v s m) (off : ∀ f ∈ s.ranges v, Apart q f) :
    ∀ w ∈ q :: poolIdle s.pool s.free s.rest s.links, TableRange v s w :=
  List.forall_mem_cons.mpr ⟨h.table_outside off, fun w mem => .inr (.inl ⟨w, mem, .refl⟩)⟩

/-- The request leaves the words of the object alone, apart from the pool. -/
theorem CacheAt.idle_object (h : CacheAt p H v s m) (off : ∀ f ∈ s.ranges v, Apart q f) :
    ∀ w ∈ q :: poolIdle s.pool s.free s.rest s.links,
      Apart w (v, 56) ∧ Apart w (v + 256#64, 200) :=
  List.forall_mem_cons.mpr ⟨⟨(off _ (.head _)).mono_right (.head (by omega)),
    (off _ (.head _)).mono_right (part_slice (o := 256) (by omega))⟩,
    fun _ mem => (h.idle_off mem).imp Apart.symm Apart.symm⟩

/-- It leaves the cells of the entries alone. -/
theorem CacheAt.idle_cell (h : CacheAt p H v s m) (off : ∀ f ∈ s.ranges v, Apart q f)
    (mem : c ∈ s.cells) : ∀ w ∈ q :: poolIdle s.pool s.free s.rest s.links, Apart w c :=
  List.forall_mem_cons.mpr ⟨h.pooled.off (CacheShape.cell_mem mem) (h.off_pool off),
    fun _ inside => ((h.pooled.idle inside).2.1 _ mem).symm⟩

/-- It leaves the array alone. -/
theorem CacheAt.idle_array (h : CacheAt p H v s m) (off : ∀ f ∈ s.ranges v, Apart q f) :
    ∀ w ∈ q :: poolIdle s.pool s.free s.rest s.links, Apart w (s.array, 8 * s.count) := by
  rcases h.array_case with eq | mem | mem
  · rw [eq]
    exact fun w at_ => (h.idle_object off w at_).2.mono_right
      (table_slice (o := 440) (by omega))
  · exact h.idle_cell off (CacheShape.lone_cell (List.mem_append_left _ mem))
  · refine List.forall_mem_cons.mpr ⟨h.array_off off, fun w at_ => ?_⟩
    exact ((h.pooled.idle at_).2.2 _ fun f inside =>
      h.large_off mem f (.tail _ (List.mem_append_left _ inside))).symm

/-- The new ranges of the cache were not in use. -/
theorem CacheAt.allocated_spread (h : CacheAt p H v s m)
    (spread : Spread H m (poolParts s.pool s.links s.chunks) (poolParts s.pool links chunks)) :
    Spread H m (s.ranges v) ((s.allocated x free rest links chunks).ranges v) := by
  intro x taken out
  have old := outside_iff.mp out
  refine outside_iff.mpr fun f mem hit => ?_
  simp only [CacheShape.ranges, CacheShape.allocated, List.mem_cons, List.mem_append] at mem
  rcases mem with rfl | mem | mem
  · exact old _ (.head _) hit
  · exact outside_iff.mp (h.outside_new spread taken out) f (List.mem_append.mpr mem) hit
  · exact old f (.tail _ (List.mem_append_right _ (List.mem_append.mpr mem))) hit

/-- The cache with the new cell. The range `q` is the stack. -/
theorem CacheAt.allocated (h : CacheAt p H v s m) (none : s.extra = [])
    (off : ∀ f ∈ s.ranges v, Apart q f)
    (step : Since H [] (q :: poolIdle s.pool s.free s.rest s.links) k m heap)
    (pooled : PoolAt p H s.pool ((x, 120) :: s.cells) free rest links chunks heap)
    (spread : Spread H m (poolParts s.pool s.links s.chunks) (poolParts s.pool links chunks)) :
    CacheAt p H v (s.allocated x free rest links chunks) heap := by
  have object := h.idle_object off
  have plain : Through H H.room [] (q :: poolIdle s.pool s.free s.rest s.links) k m heap :=
    step.plain
  have range := h.idle_range off
  have word (o k : Nat) (fit : 256 ≤ o ∧ o + k ≤ 456) :
      Copy m heap (v + BitVec.ofNat 64 o) (v + BitVec.ofNat 64 o) k :=
    step.copy (taken_part h.taken (part_slice fit.2)) fun w mem =>
      (object w mem).2.mono_right (table_slice fit)
  have cells : ((x, 120) :: s.cells).Perm (s.allocated x free rest links chunks).cells := by
    simp only [CacheShape.cells, CacheShape.allocated, none, List.append_nil]
    rw [← List.append_assoc]
    exact (List.perm_append_singleton _ _).symm
  have large : ∀ c ∈ s.large, c = (s.array, 8 * s.count) ∧ 18 < s.count := fun c mem => by
    unfold CacheShape.large at mem
    split at mem
    · exact ⟨List.mem_singleton.mp mem, ‹_›⟩
    · simp at mem
  exact
    { object := h.object
      taken := step.owned h.taken
      k0 := (read_copied (word 368 8 (by omega))).trans h.k0
      k1 := (read_copied (word 376 8 (by omega))).trans h.k1
      pool := (read_copied (word 384 8 (by omega))).trans h.pool
      place := h.place
      array := (read_copied (word 392 8 (by omega))).trans h.array
      count := (read_copied (word 400 8 (by omega))).trans h.count
      size := (read_copied (word 416 8 (by omega))).trans h.size
      factor := (read_copied (word 424 4 (by omega))).trans h.factor
      some := h.some
      few := h.few
      less := h.less
      owned := h.owned
      held := h.held.imp id (Or.imp id fun ⟨more, live, nonzero⟩ =>
        ⟨more, plain.blocks _ _ (by dsimp only [CacheShape.allocated]; omega) nonzero live
          (outside_iff.mpr (by simp)), nonzero⟩)
      row := by
        obtain ⟨slot, row, place⟩ := h.row
        refine ⟨slot, row.copied (word 408 8 (by omega)) (fun z mem => ?_)
          (step.copy h.array_taken (h.idle_array off)) (fun z mem => ?_), place⟩
        · obtain ⟨d, here, rfl⟩ := List.mem_map.mp mem
          exact step.copy (taken_part (h.entries d here).taken (.head (by omega))) fun w inside =>
            (h.idle_cell off (CacheShape.entry_cell here) w inside).mono_right (.head (by omega))
        · obtain ⟨d, here, rfl⟩ := List.mem_map.mp mem
          exact place d here ▸ CacheShape.bucket_lt h.some _
      entries := fun d mem => h.kept_entry plain range (by simp) mem
      distinct := h.distinct
      ring := h.kept_ring plain range
      once := h.once
      ringed := h.ringed
      pooled := pooled.perm cells.symm
      apart := h.ranges_new rfl (.refl _) pooled.parts spread fun c mem f inside => by
        obtain ⟨rfl, more⟩ := large c mem
        simp only [CacheShape.allocated, List.mem_cons, List.mem_append] at inside
        rcases inside with rfl | inside | inside
        · exact (h.large_off mem _ (.head _)).symm
        · exact spread.apart h.array_taken (fun g at_ =>
            (h.large_off mem g (.tail _ (List.mem_append_left _ at_))).symm) f inside
        · exact (h.large_off mem f (.tail _ (List.mem_append_right _ inside))).symm }

end BtcLean.Impl.ISA.RV64.Chain
