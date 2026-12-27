import BtcLean.Impl.ISA.RV64.Chain.Active.EntryVector
import BtcLean.Impl.ISA.RV64.Chain.HeightTable

/-!
# The vector for the heights of the spent coins

`ConnectBlock` keeps one vector of numbers of four bytes for all transactions. For each transaction
it changes the length of the vector and then stores all heights. This module describes the vector
without its numbers.

Checked claims:

* `HeightVector.past`: the vector survives a step that keeps its header and its block.
* `HeightVector.extended`: the vector after a store of a later end in the old block.
* `HeightVector.resized`: the vector after a store of its end.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The vector object at `c` holds `n` numbers. Its block starts at `a` and has room for `cap`
numbers. -/
structure HeightVector (p : Permissions) (H : Heap (Data p)) (c a : Word) (cap n : Nat)
    (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (c, 24)
  /-- The object is in use. -/
  taken : H.Owned m c 24
  /-- The start of the block. -/
  first : readLE m c 8 = a
  /-- The end of the numbers. -/
  last : readLE m (c + 8#64) 8 = a + BitVec.ofNat 64 (4 * n)
  /-- The end of the block. -/
  edge : readLE m (c + 16#64) 8 = a + BitVec.ofNat 64 (4 * cap)
  /-- The numbers fit the block. -/
  fit : n ≤ cap
  /-- The block is not too large. -/
  small : 4 * cap ≤ largeLimit
  /-- The program may use the block. -/
  own : Owned p.readable p.writable 8 (a, 4 * cap)
  /-- There is a block, or the pointers are null. -/
  live : cap = 0 ∧ a = 0#64 ∨ 0 < cap ∧ a ≠ 0#64 ∧ H.block m a (4 * cap)
  /-- The object is not in its block. -/
  gap : Apart (c, 24) (a, 4 * cap)

variable {p : Permissions} {H : Heap (Data p)} {a b c : Word} {cap i k n : Nat}
  {S gone : List (Word × Nat)} {m heap : Memory}

/-- The block is in use. -/
theorem HeightVector.block (h : HeightVector p H c a cap n m) : H.Owned m a (4 * cap) := by
  rcases h.live with ⟨rfl, _⟩ | ⟨_, _, live⟩
  · exact fun i lt => absurd lt (Nat.not_lt_zero i)
  · exact Heap.block_owned live

/-- The program may use the cell of a number. -/
theorem HeightVector.cell (h : HeightVector p H c a cap n m) (lt : i < cap) :
    Owned p.readable p.writable 4 (a + BitVec.ofNat 64 (4 * i), 4) := by
  refine ⟨⟨?_, h.own.read.field (4 * i) 4 (by omega)⟩, h.own.write.field (4 * i) 4 (by omega)⟩
  have := h.own.aligned
  dsimp only at this ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The vector survives a step that keeps its header. The step may return other blocks. -/
theorem HeightVector.past (h : HeightVector p H c a cap n m) (step : Since H gone S k m heap)
    (one : ∀ q ∈ gone ++ S, Apart q (c, 24)) (two : ∀ q ∈ gone, Apart q (a, 4 * cap))
    (some : ∀ g ∈ gone, 0 < g.2) : HeightVector p H c a cap n heap := by
  have object : Copy m heap c c 24 := keeps_copy step.keeps h.taken one
  obtain ⟨own, taken, first, last, edge, fit, small, array, live, gap⟩ := h
  refine ⟨own, fun i lt => step.used _ (taken i lt) fun q mem => ?_, by rv_fact, by rv_fact,
    by rv_fact, fit, small, array, live.imp id ?_, gap⟩
  · exact (one q (List.mem_append_left _ mem)).reads i lt
  · rintro ⟨pos, nonzero, live⟩
    refine ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live fun g mem eq => ?_⟩
    refine two g mem a ?_ ?_
    · rw [Hits, eq, BitVec.sub_self]
      exact some g mem
    · rw [Hits, BitVec.sub_self]
      exact Nat.mul_pos (by decide) pos

/-- The vector after a store of its end. -/
theorem HeightVector.resized (h : HeightVector p H c a cap n m) (le : k ≤ cap)
    (stores : Changes [(c + 8#64, 8)] m heap)
    (value : readLE heap (c + 8#64) 8 = a + BitVec.ofNat 64 (4 * k)) :
    HeightVector p H c a cap k heap ∧ Since H [] [(c, 24)] 0 m heap := by
  obtain ⟨own, taken, first, last, edge, fit, small, array, live, gap⟩ := h
  have field : Part (c + 8#64, 8) (c, 24) := by region
  have step : Since H [] [(c, 24)] 0 m heap :=
    .changes (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, field⟩))
      (List.forall_mem_singleton.mpr taken)
  have front : Copy m heap c c 8 := changes_copy stores (List.forall_mem_singleton.mpr (by region))
  have back : Copy m heap (c + 16#64) (c + 16#64) 8 :=
    changes_copy stores (List.forall_mem_singleton.mpr (by region))
  refine ⟨⟨own, step.owned taken, by rv_fact, value, by rv_fact, le, small, array,
    live.imp id ?_, gap⟩, step⟩
  rintro ⟨pos, nonzero, live⟩
  exact ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live (by simp)⟩

/-- The vector with a later end, after stores behind the old numbers. -/
theorem HeightVector.extended {T : Word × Nat} (h : HeightVector p H c a cap n m)
    (space : n + k ≤ cap)
    (stores : Changes [(a + BitVec.ofNat 64 (4 * n), 4 * k), (c + 8#64, 8), T] m heap)
    (one : Apart T (c, 24)) (used : H.Owned m T.1 T.2)
    (last' : readLE heap (c + 8#64) 8 = a + BitVec.ofNat 64 (4 * (n + k))) :
    HeightVector p H c a cap (n + k) heap ∧
      Since H [] [(a, 4 * cap), (c, 24), T] 0 m heap := by
  have block := h.block
  obtain ⟨own, taken, first, last, edge, fit, small, array, live, gap⟩ := h
  have tail : Part (a + BitVec.ofNat 64 (4 * n), 4 * k) (a, 4 * cap) :=
    part_slice (by omega)
  have field : Part (c + 8#64, 8) (c, 24) := by region
  have step : Since H [] [(a, 4 * cap), (c, 24), T] 0 m heap := by
    refine .changes (stores.parts ?_) ?_ <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    · exact ⟨⟨_, .head _, tail⟩, ⟨_, .tail _ (.head _), field⟩, ⟨_, .tail _ (.tail _ (.head _)),
        .refl⟩⟩
    · exact ⟨block, taken, used⟩
  have away (o : Nat) (sep : o + 8 ≤ 8 ∨ 16 ≤ o) (fit : o + 8 ≤ 24) :
      Copy m heap (c + BitVec.ofNat 64 o) (c + BitVec.ofNat 64 o) 8 := changes_copy stores (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨(gap.symm.mono tail).mono_right (part_slice fit), ?_, one.mono_right (part_slice fit)⟩
    rcases sep with low | high
    · exact slice_apart (o := o) (k := 8) (q := 8) (j := 8) low (by decide)
    · exact (slice_apart (o := 8) (k := 8) (q := o) (j := 8) high (by omega)).symm)
  have first' := (read_copied (away 0 (.inl (by decide)) (by decide))).trans
    ((congrArg (readLE m · 8) (BitVec.add_zero c)).trans first)
  have edge' := (read_copied (away 16 (.inr (by decide)) (by decide))).trans edge
  rw [BitVec.add_zero] at first'
  refine ⟨⟨own, step.owned taken, first', last', edge', space, small, array, live.imp id ?_, gap⟩,
    step⟩
  rintro ⟨pos, nonzero, live⟩
  exact ⟨pos, nonzero, step.blocks _ _ (by omega) nonzero live (by simp)⟩

end BtcLean.Impl.ISA.RV64.Chain
