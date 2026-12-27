import BtcLean.Impl.ISA.RV64.Chain.Coins.Through
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Chained
import BtcLean.Impl.ISA.RV64.Chain.Slices

/-!
# The memory pool of a coin cache

`PoolResource` asks the allocator for chunks of 256 KiB and cuts small cells off them. Cells
that come back go to a list for their size. The pool object has 200 bytes: the size of a
chunk, the list of all chunks at 8, the heads of 19 lists of free cells at 32, and the bounds
of the unused end of the last chunk at 184 and 192. This module has the pool without these
bounds, because they are wrong for a moment while the pool gets a new chunk.

Checked claims:

* `PoolHeld.through`: the pool survives a step that changes only cells in use and other memory.
* `PoolHeld.cell`: the program may use a cell.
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

/-- The pool at `P`, without the bounds of its unused end. The cells `cells` are in use, the
cells `free` are not, and `rest` is the end of the last chunk. -/
structure PoolHeld (p : Permissions) (H : Heap (Data p)) (P : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (P, 200)
  /-- The object is in use. -/
  taken : H.Owned m P 200
  /-- The size of a chunk. -/
  size : readLE m P 8 = 262144#64
  /-- The lists of the free cells. -/
  lists : ∀ i < 19, Chained m (P + BitVec.ofNat 64 (32 + 8 * i)) (cellsOf free (8 * i))
  /-- The sizes of the free cells. -/
  sizes : ∀ c ∈ free, ∃ i, 0 < i ∧ i < 19 ∧ c.2 = 8 * i
  /-- The size of the unused end. -/
  whole : rest.2 % 8 = 0
  /-- It is not larger than a chunk. -/
  short : rest.2 ≤ 262144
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
theorem PoolHeld.cell (h : PoolHeld p H P cells free rest links chunks m)
    (mem : c ∈ rest :: (free ++ cells)) :
    Owned p.readable p.writable 8 c ∧ H.Owned m c.1 c.2 := by
  obtain ⟨f, inside, piece⟩ := h.inside c mem
  obtain ⟨own, live, -⟩ := h.blocks f (List.mem_append_right _ inside)
  exact ⟨piece.owned own, taken_part (H.inside _ _ _ live) piece.part⟩

/-- A range that is apart from the blocks of the pool is apart from the cells. -/
theorem PoolHeld.off (h : PoolHeld p H P cells free rest links chunks m)
    (mem : c ∈ rest :: (free ++ cells)) (off : ∀ f ∈ poolParts P links chunks, Apart q f) :
    Apart q c := by
  obtain ⟨f, inside, piece⟩ := h.inside c mem
  exact (off f (by simp [poolParts, inside])).mono_right piece.part

/-- The pool object and the nodes of the list are apart from the cells. -/
theorem PoolHeld.beside (h : PoolHeld p H P cells free rest links chunks m)
    (mem : c ∈ rest :: (free ++ cells)) : ∀ f ∈ (P, 200) :: links, Apart f c := by
  intro f inside
  obtain ⟨g, other, piece⟩ := h.inside c mem
  have parts := h.parts
  rw [poolParts, ← List.cons_append, List.pairwise_append] at parts
  exact (parts.2.2 f inside g other).mono_right piece.part

/-- The cells in use are apart from the others. -/
theorem PoolHeld.other (h : PoolHeld p H P cells free rest links chunks m) (mem : c ∈ cells)
    (idle : q ∈ rest :: free) : Apart q c := by
  have apart := h.apart
  rw [← List.cons_append, List.pairwise_append] at apart
  exact apart.2.2 q idle c mem

/-- The ranges that the pool itself reads. -/
theorem PoolHeld.idle (h : PoolHeld p H P cells free rest links chunks m)
    (mem : c ∈ (P, 200) :: (links ++ rest :: free)) :
    H.Owned m c.1 c.2 ∧ (∀ d ∈ cells, Apart d c) ∧
      ∀ q, (∀ f ∈ poolParts P links chunks, Apart q f) → Apart q c := by
  rw [← List.cons_append] at mem
  rcases List.mem_append.mp mem with mem | mem
  · have part : c ∈ poolParts P links chunks := by
      simp only [poolParts, List.mem_cons, List.mem_append] at mem ⊢
      tauto
    refine ⟨?_, fun d inside => (h.beside (by simp [inside]) c mem).symm, fun q off => off c part⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.taken
    · exact H.inside _ _ _ (h.blocks c (List.mem_append_left _ mem)).2.1
  · have mem' : c ∈ rest :: (free ++ cells) := by
      simp only [List.mem_cons, List.mem_append] at mem ⊢
      tauto
    exact ⟨(h.cell mem').2, fun d inside => (h.other inside mem).symm, fun q => h.off mem'⟩

/-- What a step leaves alone. It may change cells in use, the ranges `X` and other memory. -/
theorem PoolHeld.copies {X : List (Word × Nat)} (h : PoolHeld p H P cells free rest links chunks m)
    (step : Through H R F T k m heap) (away : ∀ q ∈ F, ∀ f ∈ poolParts P links chunks, Apart q f)
    (off : ∀ q ∈ T, (∃ c ∈ X ++ cells, Part q c) ∨ ∀ f ∈ poolParts P links chunks, Apart q f)
    (mem : c ∈ (P, 200) :: (links ++ rest :: free)) (part : Part q c) (gap : ∀ x ∈ X, Apart x q) :
    Copy m heap q.1 q.1 q.2 := by
  obtain ⟨own, one, two⟩ := h.idle mem
  refine step.copy (taken_part own part) fun t inside => ?_
  rcases List.mem_append.mp inside with inside | inside
  · exact (two t (away t inside)).mono_right part
  · rcases off t inside with ⟨d, mine, sub⟩ | off
    · rcases List.mem_append.mp mine with mine | mine
      · exact (gap d mine).mono sub
      · exact ((one d mine).mono sub).mono_right part
    · exact (two t off).mono_right part

/-- The blocks of the pool stay blocks. -/
theorem PoolHeld.lasting (h : PoolHeld p H P cells free rest links chunks m)
    (step : Through H R F T k m heap) (away : ∀ q ∈ F, ∀ f ∈ poolParts P links chunks, Apart q f) :
    ∀ f ∈ links ++ chunks, Owned p.readable p.writable 8 f ∧ H.block heap f.1 f.2 ∧
      f.1 ≠ 0#64 ∧ 0 < f.2 := by
  intro f mem
  obtain ⟨own, live, nonzero, pos⟩ := h.blocks f mem
  exact ⟨own, step.blocks _ _ pos nonzero live (outside_apart (a := f.1) (n := f.2)
    (fun q inside => away q inside f (.tail _ mem)) (by rwa [Hits, BitVec.sub_self])),
    nonzero, pos⟩

/-- The pool survives a step that leaves its blocks alone or changes cells in use. -/
theorem PoolHeld.through (h : PoolHeld p H P cells free rest links chunks m)
    (step : Through H R F T k m heap) (away : ∀ q ∈ F, ∀ f ∈ poolParts P links chunks, Apart q f)
    (off : ∀ q ∈ T, (∃ c ∈ cells, Part q c) ∨ ∀ f ∈ poolParts P links chunks, Apart q f) :
    PoolHeld p H P cells free rest links chunks heap := by
  have copy : Copy m heap P P 200 :=
    h.copies (X := []) step away off (.head _) .refl (by simp)
  have cell (c : Word × Nat) (mem : c ∈ free) : Copy m heap c.1 c.1 c.2 :=
    h.copies (X := []) step away off (by simp [mem]) .refl (by simp)
  refine { h with
    taken := step.owned h.taken fun f mem => away f mem _ (.head _)
    size := (read_copied (copy_head copy (by omega))).trans h.size
    lists := fun i lt => (h.lists i lt).copied ?_ ?_
    blocks := h.lasting step away
    tail := ?_ }
  · exact copy_slice copy (by omega)
  · intro x mem
    have mem := mem_cells.mp mem
    obtain ⟨j, pos, -, eq⟩ := h.sizes _ mem
    exact copy_head (cell _ mem) (by omega)
  · rw [read_copied (copy_slice copy (o := 16) (k := 8) (by omega))]
    exact h.tail

end BtcLean.Impl.ISA.RV64.Chain
