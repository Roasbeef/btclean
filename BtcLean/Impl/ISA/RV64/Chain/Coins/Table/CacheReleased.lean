import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheAllocated
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheErase

/-!
# A node that the coin cache does not need

`emplace` makes a node before it looks for the outpoint. When the cache has an entry for the
outpoint, the node goes back to the pool.

Checked claims:

* `CacheAt.released`: the cache after the function has put the node on the list of free cells.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v x : Word} {s : CacheShape} {m heap : Memory}

/-- The parts of a cache whose lone cell `x` is free again. -/
def CacheShape.released (s : CacheShape) (x : Word) : CacheShape :=
  { s with extra := [], free := (x, 120) :: s.free }

/-- The cache without the lone cell `x`. -/
theorem CacheAt.released (h : CacheAt p H v s m) (lone : s.extra = [(x, 120)])
    (changes : Changes [(x, 8), headOf s.pool 15] m heap)
    (link : readLE heap x 8 = readLE m (headOf s.pool 15).1 8)
    (head : readLE heap (headOf s.pool 15).1 8 = x) :
    CacheAt p H v (s.released x) heap ∧ Since H [] [(x, 8), headOf s.pool 15] 0 m heap := by
  have off : ∀ f ∈ s.ranges v, Apart (0#64, 0) f := fun f _ y hit =>
    absurd hit (Nat.not_lt_zero _)
  have headPart : Part (headOf s.pool 15) (s.pool, 200) := head_part (by omega)
  have cellPart : Part (x, 8) (x, 120) := .head (by omega)
  have mine : (x, 120) ∈ s.small ++ s.extra := List.mem_append_right _ (lone ▸ .head _)
  have inside := CacheShape.cell_mem (CacheShape.lone_cell mine)
  have cell := h.pooled.cell inside
  have two {P : Word × Nat → Prop} (one : P (x, 8)) (two : P (headOf s.pool 15)) :
      ∀ w ∈ [(x, 8), headOf s.pool 15], P w := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨one, two⟩
  have since := Since.changes (H := H) changes (two
    (P := fun w => H.Owned m w.1 w.2) (taken_part cell.2 cellPart)
      (taken_part h.pooled.taken headPart))
  have plain : Through H H.room [] [(x, 8), headOf s.pool 15] 0 m heap := since.plain
  have range : ∀ w ∈ [(x, 8), headOf s.pool 15], TableRange v s w :=
    two (.inr (.inr (.inr (.inl ⟨_, mine, cellPart⟩))))
      (.inr (.inl ⟨_, by simp [poolIdle], headPart⟩))
  have poolIn : (s.pool, 200) ∈ (0#64, 0) :: poolIdle s.pool s.free s.rest s.links := by
    simp [poolIdle]
  have object : ∀ w ∈ [(x, 8), headOf s.pool 15], Apart w (v + 256#64, 200) :=
    two (((h.cell_off inside).symm.mono cellPart).mono_right (part_slice (o := 256) (by omega)))
      ((h.idle_object off _ poolIn).2.mono headPart)
  have array : ∀ w ∈ [(x, 8), headOf s.pool 15], Apart w (s.array, 8 * s.count) :=
    two ((h.array_cell (List.mem_append_right _ (lone ▸ .head _))).symm.mono cellPart)
      ((h.idle_array off _ poolIn).mono headPart)
  have node {d : Entry} (at_ : d ∈ s.entries) :
      ∀ w ∈ [(x, 8), headOf s.pool 15], Apart w d.range :=
    two ((h.lone_apart mine at_).mono cellPart)
      ((h.idle_cell off (CacheShape.entry_cell at_) _ poolIn).mono headPart)
  have word (o k : Nat) (fit : 256 ≤ o ∧ o + k ≤ 456) :
      Copy m heap (v + BitVec.ofNat 64 o) (v + BitVec.ofNat 64 o) k :=
    plain.copy (taken_part h.taken (part_slice fit.2)) fun w mem =>
      (object w mem).mono_right (table_slice fit)
  have cells : s.cells.Perm ((x, 120) :: (s.released x).cells) := by
    simp only [CacheShape.cells, CacheShape.released, lone, List.append_nil]
    rw [← List.append_assoc]
    exact List.perm_append_singleton _ _
  refine ⟨?_, since⟩
  exact
    { object := h.object
      taken := since.owned h.taken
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
        ⟨more, plain.blocks _ _ (by dsimp only [CacheShape.released]; omega) nonzero live
          (outside_iff.mpr (by simp)), nonzero⟩)
      row := by
        obtain ⟨slot, row, place⟩ := h.row
        refine ⟨slot, row.copied (word 408 8 (by omega)) (fun z mem => ?_)
          (plain.copy h.array_taken array) (fun z mem => ?_), place⟩
        · obtain ⟨d, here, rfl⟩ := List.mem_map.mp mem
          exact plain.copy (taken_part (h.entries d here).taken (.head (by omega)))
            fun w inside => (node here w inside).mono_right (.head (by omega))
        · obtain ⟨d, here, rfl⟩ := List.mem_map.mp mem
          exact place d here ▸ CacheShape.bucket_lt h.some _
      entries := fun d mem => h.kept_entry plain range (by simp) mem
      distinct := h.distinct
      ring := h.kept_ring plain range
      once := h.once
      ringed := h.ringed
      pooled := (h.pooled.perm cells.symm).push (i := 15) (by omega) (by omega) since
        (two (.inl ⟨_, .tail _ (.head _), cellPart⟩) (.inl ⟨_, .head _, .refl⟩)) link head
      apart := h.apart }

end BtcLean.Impl.ISA.RV64.Chain
