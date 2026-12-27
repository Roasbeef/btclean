import BtcLean.Impl.ISA.RV64.Chain.Connect.RunState

/-!
# The cells of the vector of heights

Checked claims:

* `cells_size`: the size of the cells as the code computes it.
* `RunState.cells_changed`: the state after code that changes the cells.
* `RunState.cell_stored`: the state after a store to a cell.
* `CellsHold.next`: the cells of the first inputs, after the store for one more input.
* `CellsHold.copied`: the cells after a step that keeps the block.
* `RunState.table`: all cells make the table that `SequenceLocks` reads.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u w : Nat → Word} {cell a s : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' T : List (Word × Nat)}
  {coins : UtxoSet} {o : RunOwn} {spent len i j n fees cost : Nat} {hs : List Nat}
  {m heap out : Memory}

/-- The size of `n` cells. -/
theorem cells_size : BitVec.ofNat 64 n <<< 2 = BitVec.ofNat 64 (4 * n) := by
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = x
  bv_decide

/-- The cells of the first `i` inputs hold their heights. -/
def CellsHold (s : Word) (hs : List Nat) (i : Nat) (heap : Memory) : Prop :=
  ∀ j < i, ∀ h, hs[j]? = some h → readLE heap (s + BitVec.ofNat 64 (4 * j)) 4 = BitVec.ofNat 64 h

/-- They do so after a step that keeps the block. -/
theorem CellsHold.copied (h : CellsHold s hs i heap) (same : Copy heap out s s (4 * n))
    (le : i ≤ n) : CellsHold s hs i out := fun j lt x at_ =>
  (read_copied (copy_slice same (by omega))).trans (h j lt x at_)

/-- One more cell. -/
theorem CellsHold.next (h : CellsHold s hs i heap) (small : i < 2 ^ 61)
    (stores : Changes [(s + BitVec.ofNat 64 (4 * i), 4)] heap out)
    (value : ∀ x, hs[i]? = some x →
      readLE out (s + BitVec.ofNat 64 (4 * i)) 4 = BitVec.ofNat 64 x) :
    CellsHold s hs (i + 1) out := fun j lt x at_ => by
  by_cases last : j = i
  · exact last ▸ value x (last ▸ at_)
  · have copy : Copy heap out (s + BitVec.ofNat 64 (4 * j)) (s + BitVec.ofNat 64 (4 * j)) 4 :=
      changes_copy stores (List.forall_mem_singleton.mpr
        (slice_apart (o := 4 * j) (k := 4) (q := 4 * i) (j := 4) (by omega) (by omega)))
    exact (read_copied copy).trans (h j (by omega) x at_)

/-- The state after code that changes the cells and scratch parts of the stack. -/
theorem RunState.cells_changed
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap)
    (stores : Changes (T ++ [(o.heights, 4 * len)]) heap out) (still : Frozen p heap out)
    (parts : ∀ q ∈ T, ∃ z ∈ connectScratch r, Part q z) (kept : Keeps runKept w u) :
    RunState V lib cell r C K F m a i cost fees coins spent F' o len w out := by
  have fit := h.memory.heights.fit
  have own := h.memory.heights.block
  have away : ∀ q ∈ T, Apart q (r 2 - 2176#64, 24) := fun q mem => by
    obtain ⟨z, scratch, part⟩ := parts q mem
    exact (connectScratch_apart z scratch _ (List.mem_append_right _ (by
      simp [connectVaried]))).mono part
  have taken : ∀ q ∈ T, H.Owned heap q.1 q.2 := fun q mem => by
    obtain ⟨z, scratch, part⟩ := parts q mem
    exact taken_part (h.memory.over.mine _ (.head _)) (part.trans (connectScratch_part z scratch))
  by_cases none : o.room = 0
  · have few : 4 * len = 0 := by omega
    rw [few] at stores
    have step : Since H [] T 0 heap out := .changes (fun x gap => stores x (outside_iff.mpr
      (List.forall_mem_append.mpr ⟨outside_iff.mp gap, List.forall_mem_singleton.mpr
        (Nat.not_lt_zero _)⟩))) taken
    exact h.resize step (by simp) still (fun q mem => .inr (parts q mem))
      (h.memory.heights.past step away (by simp) (by simp)) (.inl rfl) kept
  have step : Since H [] (T ++ [o.heightBlock]) 0 heap out := by
    refine .changes (stores.parts fun q mem => ?_) fun q mem => ?_
    · rcases List.mem_append.mp mem with mem | mem
      · exact ⟨q, List.mem_append_left _ mem, .refl⟩
      · rw [List.mem_singleton.mp mem]
        exact ⟨_, List.mem_append_right _ (.head _), .head (by omega)⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact taken q mem
      · rw [List.mem_singleton.mp mem]
        exact own
  have heights := h.memory.heights.past step (fun q mem => by
    rcases List.mem_append.mp ((List.nil_append _).symm ▸ mem) with mem | mem
    · exact away q mem
    · rw [List.mem_singleton.mp mem]
      exact h.memory.heights.gap.symm) (by simp) (by simp)
  have gone : Since H [o.heightBlock] T 0 heap out :=
    ⟨fun x own gap => step.keeps x own fun q mem => gap q (by
        simpa [or_comm] using mem),
      fun x own _ => step.used x own (by simp [Outside]),
      fun a k pos nonzero live _ => step.blocks a k pos nonzero live (by simp), step.room⟩
  exact h.resize gone (List.forall_mem_singleton.mpr ⟨rfl, Nat.mul_pos (by decide) (by omega)⟩)
    still (fun q mem => .inr (parts q mem)) heights (.inl rfl) kept

/-- The state after a store to a cell. -/
theorem RunState.cell_stored
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o len u heap) (lt : j < len)
    (stores : Changes [(o.heights + BitVec.ofNat 64 (4 * j), 4)] heap out) :
    RunState V lib cell r C K F m a i cost fees coins spent F' o len u out ∧ Frozen p heap out := by
  have fit := h.memory.heights.fit
  have small := h.memory.heights.small
  unfold largeLimit at small
  have still : Frozen p heap out := changes_frozen stores (List.forall_mem_singleton.mpr
    (h.memory.heights.cell (i := j) (by omega)).write)
  exact ⟨h.cells_changed (T := []) (stores.parts (List.forall_mem_singleton.mpr
    ⟨_, .head _, part_slice (by omega)⟩)) still (by simp) fun _ _ => rfl, still⟩

/-- The cells of all inputs are the table that `SequenceLocks` reads. -/
theorem RunState.table
    (h : RunState V lib cell r C K F m a i cost fees coins spent F' o hs.length u heap)
    (cells : CellsHold o.heights hs hs.length heap) :
    HeightTable p (r 2 - 2176#64) o.heights hs heap := by
  obtain ⟨object, taken, first, last, edge, fit, small, own, live, gap⟩ := h.memory.heights
  unfold largeLimit at small
  have block : Part (o.heights, 4 * hs.length) (o.heights, 4 * o.room) := .head (by omega)
  refine ⟨by region, first, last, by omega, ?_, ?_, fun j _ lt => ?_⟩
  · refine ⟨⟨?_, ?_, fun i lt => own.read.2 i (by dsimp only at lt ⊢; omega)⟩, ?_, fun i lt =>
      own.write.2 i (by dsimp only at lt ⊢; omega)⟩
    · have := own.aligned
      dsimp only at this ⊢
      omega
    all_goals
      have := own.read.1
      dsimp only at this ⊢
      omega
  · exact (gap.symm.mono block).mono_right (.head (by decide))
  · rw [shift_two, BitVec.add_comm]
    exact cells j lt _ (List.getElem?_eq_getElem lt)

end BtcLean.Impl.ISA.RV64.Chain
