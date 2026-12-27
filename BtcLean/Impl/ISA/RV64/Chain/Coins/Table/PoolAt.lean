import BtcLean.Impl.ISA.RV64.Chain.Coins.Through
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Chained
import BtcLean.Impl.ISA.RV64.Chain.Slices

/-!
# The memory pool of a coin cache

`PoolResource` asks the allocator for chunks of 256 KiB and cuts small cells off them. Cells
that come back go to a list for their size. The pool object has 200 bytes: the size of a
chunk, the list of all chunks at 8, the heads of 19 lists of free cells at 32, and the bounds
of the unused end of the last chunk at 184 and 192.

Checked claims:

* `PoolAt.through`: the pool survives a step that changes only cells in use and other memory.
* `PoolAt.cell`: the program may use a cell.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The addresses of the free cells of `k` bytes, in the order of their list. -/
def cellsOf (free : List (Word × Nat)) (k : Nat) : List Word :=
  (free.filter fun c => c.2 == k).map Prod.fst

/-- The cell `c` is a piece of the block `f`. -/
def PieceOf (c f : Word × Nat) : Prop :=
  ∃ o, o % 8 = 0 ∧ c.1 = f.1 + BitVec.ofNat 64 o ∧ o + c.2 ≤ f.2

/-- The blocks of the pool: its object, the nodes of the list of chunks and the chunks. -/
def poolParts (P : Word) (links chunks : List (Word × Nat)) : List (Word × Nat) :=
  (P, 200) :: (links ++ chunks)

/-- The pool at `P`. The cells `cells` are in use, the cells `free` are not, and `rest` is the
end of the last chunk. -/
structure PoolAt (p : Permissions) (H : Heap (Data p)) (P : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (P, 200)
  /-- The object is in use. -/
  taken : H.Owned m P 200
  /-- The size of a chunk. -/
  size : readLE m P 8 = 262144#64
  /-- The lists of the free cells. -/
  lists : ∀ i < 19, Chained m (P + 32#64 + BitVec.ofNat 64 (8 * i)) (cellsOf free (8 * i))
  /-- The sizes of the free cells. -/
  sizes : ∀ c ∈ free, ∃ i, 0 < i ∧ i < 19 ∧ c.2 = 8 * i
  /-- The start of the unused end. -/
  start : readLE m (P + 184#64) 8 = rest.1
  /-- The limit of the unused end. -/
  stop : readLE m (P + 192#64) 8 = rest.1 + BitVec.ofNat 64 rest.2
  /-- The size of the unused end. -/
  whole : rest.2 % 8 = 0
  /-- All of it lies in the chunks. -/
  inside : ∀ c ∈ rest :: (free ++ cells), ∃ f ∈ chunks, PieceOf c f
  /-- The cells do not overlap. -/
  apart : (rest :: (free ++ cells)).Pairwise Apart
  /-- The chunks and the nodes of their list are blocks. -/
  blocks : ∀ f ∈ links ++ chunks, Owned p.readable p.writable 8 f ∧ H.block m f.1 f.2 ∧
    f.1 ≠ 0#64 ∧ 0 < f.2
  /-- The last node of the list of chunks. -/
  tail : readLE m (P + 16#64) 8 = P + 8#64 ∨ (readLE m (P + 16#64) 8, 24) ∈ links
  /-- The blocks do not overlap. -/
  parts : (poolParts P links chunks).Pairwise Apart

variable {p : Permissions} {H : Heap (Data p)} {P : Word} {cells free : List (Word × Nat)}
  {rest q c : Word × Nat} {links chunks F T : List (Word × Nat)} {R : Memory → Nat → Prop}
  {k : Nat} {m heap : Memory}

/-- The cells of a list. -/
theorem mem_cells {x : Word} : x ∈ cellsOf free k ↔ (x, k) ∈ free := by
  simp only [cellsOf, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨fun ⟨⟨_, _⟩, ⟨mem, rfl⟩, rfl⟩ => mem, fun mem => ⟨_, ⟨mem, rfl⟩, rfl⟩⟩

/-- A piece is a part. -/
theorem PieceOf.part (h : PieceOf c q) : Part c q := by
  obtain ⟨a, n⟩ := c
  obtain ⟨o, -, rfl, fit⟩ := h
  exact part_slice fit

/-- The program may use a piece of an aligned block. -/
theorem PieceOf.owned (h : PieceOf c q) (own : Owned p.readable p.writable 8 q) :
    Owned p.readable p.writable 8 c := by
  obtain ⟨a, n⟩ := c
  obtain ⟨o, whole, rfl, fit⟩ := h
  have aligned := own.aligned
  refine ⟨⟨?_, (owned_slice own fit).read⟩, (owned_slice own fit).write⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at aligned ⊢
  omega

/-- The program may use a cell, and the cell is in use. -/
theorem PoolAt.cell (h : PoolAt p H P cells free rest links chunks m)
    (mem : c ∈ rest :: (free ++ cells)) :
    Owned p.readable p.writable 8 c ∧ H.Owned m c.1 c.2 := by
  obtain ⟨f, inside, piece⟩ := h.inside c mem
  obtain ⟨own, live, -⟩ := h.blocks f (List.mem_append_right _ inside)
  exact ⟨piece.owned own, taken_part (H.inside _ _ _ live) piece.part⟩

/-- A range that is apart from the blocks of the pool is apart from the cells. -/
theorem PoolAt.off (h : PoolAt p H P cells free rest links chunks m)
    (mem : c ∈ rest :: (free ++ cells)) (off : ∀ f ∈ poolParts P links chunks, Apart q f) :
    Apart q c := by
  obtain ⟨f, inside, piece⟩ := h.inside c mem
  exact (off f (by simp [poolParts, inside])).mono_right piece.part

/-- The pool object and the nodes of the list are apart from the cells. -/
theorem PoolAt.beside (h : PoolAt p H P cells free rest links chunks m)
    (mem : c ∈ rest :: (free ++ cells)) : ∀ f ∈ (P, 200) :: links, Apart f c := by
  intro f inside
  obtain ⟨g, other, piece⟩ := h.inside c mem
  have parts := h.parts
  rw [poolParts, ← List.cons_append, List.pairwise_append] at parts
  exact (parts.2.2 f inside g other).mono_right piece.part

/-- The cells in use are apart from the others. -/
theorem PoolAt.other (h : PoolAt p H P cells free rest links chunks m) (mem : c ∈ cells)
    (idle : q ∈ rest :: free) : Apart q c := by
  have apart := h.apart
  rw [← List.cons_append, List.pairwise_append] at apart
  exact apart.2.2 q idle c mem

/-- The pool survives a step that leaves its blocks alone or changes cells in use. -/
theorem PoolAt.through (h : PoolAt p H P cells free rest links chunks m)
    (step : Through H R F T k m heap) (away : ∀ q ∈ F, ∀ f ∈ poolParts P links chunks, Apart q f)
    (off : ∀ q ∈ T, (∃ c ∈ cells, Part q c) ∨ ∀ f ∈ poolParts P links chunks, Apart q f) :
    PoolAt p H P cells free rest links chunks heap := by
  have clear (f : Word × Nat) (mem : f ∈ (P, 200) :: links) : ∀ q ∈ F ++ T, Apart q f := by
    have mem' : f ∈ poolParts P links chunks := by
      simp only [poolParts, List.mem_cons, List.mem_append] at mem ⊢
      tauto
    intro q inside
    rcases List.mem_append.mp inside with inside | inside
    · exact away q inside f mem'
    · rcases off q inside with ⟨c, mine, part⟩ | off
      · exact (h.beside (by simp [mine]) f mem).symm.mono part
      · exact off f mem'
  have idle (c : Word × Nat) (mem : c ∈ rest :: free) : ∀ q ∈ F ++ T, Apart q c := by
    have mem' : c ∈ rest :: (free ++ cells) := by
      simp only [List.mem_cons, List.mem_append] at mem ⊢; tauto
    intro q inside
    rcases List.mem_append.mp inside with inside | inside
    · exact h.off mem' (away q inside)
    · rcases off q inside with ⟨c', mine, part⟩ | off
      · exact (h.other mine mem).symm.mono part
      · exact h.off mem' off
  have copy := step.copy h.taken (clear _ (.head _))
  have cell (c : Word × Nat) (mem : c ∈ free) : Copy m heap c.1 c.1 c.2 :=
    step.copy (h.cell (by simp [mem])).2 (idle c (.tail _ mem))
  refine { h with
    taken := step.owned h.taken fun f mem => away f mem _ (.head _)
    size := (read_copied (copy_head copy (by omega))).trans h.size
    lists := fun i lt => (h.lists i lt).copied ?_ ?_
    start := (read_copied (copy_slice copy (o := 184) (k := 8) (by omega))).trans h.start
    stop := (read_copied (copy_slice copy (o := 192) (k := 8) (by omega))).trans h.stop
    blocks := ?_
    tail := ?_ }
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add 32]
    exact copy_slice copy (by omega)
  · intro x mem
    have mem := mem_cells.mp mem
    obtain ⟨j, pos, -, eq⟩ := h.sizes _ mem
    exact copy_head (cell _ mem) (by omega)
  · intro f mem
    obtain ⟨own, live, nonzero, pos⟩ := h.blocks f mem
    exact ⟨own, step.blocks _ _ pos nonzero live (outside_apart (a := f.1) (n := f.2)
      (fun q inside => away q inside f (.tail _ mem)) (by rwa [Hits, BitVec.sub_self])),
      nonzero, pos⟩
  · rw [read_copied (copy_slice copy (o := 16) (k := 8) (by omega))]
    exact h.tail

end BtcLean.Impl.ISA.RV64.Chain
