import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolAt

/-!
# What a step of the memory pool leaves alone

Each step of the pool changes a few words of its object and of its idle cells. All other words
keep their values.

Checked claims:

* `cellsOf_erase`: the first cell of a list leaves it.
* `PoolHeld.kept`: a range of the pool apart from the changed words keeps its bytes.
* `PoolHeld.lists_kept`: the free lists stay the same.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {P x : Word} {cells free : List (Word × Nat)}
  {rest c f : Word × Nat} {links chunks T X : List (Word × Nat)} {i j k n o : Nat}
  {m heap : Memory}

/-- The word that leads to the free cells of `8 * i` bytes. -/
abbrev headOf (P : Word) (i : Nat) : Word × Nat := (P + BitVec.ofNat 64 (32 + 8 * i), 8)

/-- The ranges that a request for a cell may change: the object, the nodes of the list of
chunks, the unused end and the free cells. -/
def poolIdle (P : Word) (free : List (Word × Nat)) (rest : Word × Nat)
    (links : List (Word × Nat)) : List (Word × Nat) := (P, 200) :: (links ++ rest :: free)

/-- A slice of a piece is a piece. -/
theorem PieceOf.slice {a : Word} (h : PieceOf (a, n) f) (whole : o % 8 = 0) (fit : o + k ≤ n) :
    PieceOf (a + BitVec.ofNat 64 o, k) f := by
  obtain ⟨b, all, eq, le⟩ := h
  dsimp only at eq le
  refine ⟨b + o, by omega, ?_, by dsimp only; omega⟩
  dsimp only
  rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The cells of another size stay the same. -/
theorem cellsOf_other (ne : c.2 ≠ k) : cellsOf (c :: free) k = cellsOf free k := by
  simp [cellsOf, ne]

/-- A cell in front of the list of its size. -/
theorem cellsOf_same : cellsOf ((x, k) :: free) k = x :: cellsOf free k := by simp [cellsOf]

/-- The first cell of a list leaves it. -/
theorem cellsOf_erase {xs : List Word} (list : cellsOf free k = x :: xs) :
    cellsOf (free.erase (x, k)) k = xs := by
  unfold cellsOf at *
  rw [← List.erase_filter]
  obtain ⟨⟨a, l⟩, rest, eq, rfl, rfl⟩ := List.map_eq_cons_iff.mp list
  have : (a, l) ∈ free.filter fun c => c.2 == k := by rw [eq]; exact .head _
  obtain rfl : l = k := by simpa using (List.mem_filter.mp this).2
  rw [eq, List.erase_cons_head]

/-- The other lists do not change. -/
theorem cellsOf_erase_other (ne : c.2 ≠ k) : cellsOf (free.erase c) k = cellsOf free k := by
  rw [cellsOf, ← List.erase_filter, List.erase_of_not_mem, ← cellsOf]
  simp [ne]

/-- A step leaves alone the blocks and the idle cells of the pool, apart from the ranges `X`. -/
def Sparing (P : Word) (cells links chunks X T : List (Word × Nat)) : Prop :=
  ∀ q ∈ T, (∃ c ∈ X ++ cells, Part q c) ∨ ∀ f ∈ poolParts P links chunks, Apart q f

/-- What stays the same in such a step. -/
theorem PoolHeld.kept (h : PoolHeld p H P cells free rest links chunks m)
    (step : Since H [] T k m heap) (off : Sparing P cells links chunks X T) {q : Word × Nat}
    (mem : c ∈ (P, 200) :: (links ++ rest :: free)) (part : Part q c) (gap : ∀ x ∈ X, Apart x q) :
    Copy m heap q.1 q.1 q.2 :=
  h.copies (F := []) step.plain (by simp) off mem part gap

/-- The free lists that a step leaves alone. -/
theorem PoolHeld.list_kept (h : PoolHeld p H P cells free rest links chunks m)
    (step : Since H [] T k m heap) (off : Sparing P cells links chunks X T) (lt : j < 19)
    (one : ∀ x ∈ X, Apart x (headOf P j))
    (two : ∀ c ∈ free, c.2 = 8 * j → 8 ≤ c.2 → ∀ x ∈ X, Apart x (c.1, 8)) :
    Chained heap (P + BitVec.ofNat 64 (32 + 8 * j)) (cellsOf free (8 * j)) := by
  refine (h.lists j lt).copied (h.kept step off (.head _) (part_slice (by omega)) one) ?_
  intro x mem
  have mem := mem_cells.mp mem
  obtain ⟨l, pos, -, eq⟩ := h.sizes _ mem
  have le : 8 ≤ 8 * j := by dsimp only at eq; omega
  exact h.kept step off (c := (x, 8 * j)) (q := (x, 8)) (by simp [mem]) (Part.head le)
    (two _ mem rfl le)

/-- Two idle ranges of a pool in a fixed order do not overlap. -/
theorem PoolHeld.free_apart (h : PoolHeld p H P cells free rest links chunks m) {c d : Word × Nat}
    (one : c ∈ free) (two : d ∈ free) (ne : c ≠ d) : Apart c d := by
  have apart := (List.pairwise_append.mp (List.pairwise_cons.mp h.apart).2).1
  have : Std.Symm (α := Word × Nat) Apart := ⟨fun _ _ gap => gap.symm⟩
  exact apart.forall one two ne

/-- The heads of two lists. -/
theorem heads_apart (one : i < 19) (two : j < 19) (ne : i ≠ j) :
    Apart (headOf P i) (headOf P j) := by
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact (slice_apart (by omega) (by omega)).symm
  · exact slice_apart (by omega) (by omega)

/-- The program may use the heads of the lists. -/
theorem PoolHeld.head_owned (h : PoolHeld p H P cells free rest links chunks m) (lt : i < 19) :
    Owned p.readable p.writable 8 (headOf P i) := by
  have := h.object.aligned
  refine ⟨⟨?_, h.object.read.field (32 + 8 * i) 8 (by omega)⟩,
    h.object.write.field (32 + 8 * i) 8 (by omega)⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
  omega

/-- The object of the pool is apart from its free cells. -/
theorem PoolHeld.free_off (h : PoolHeld p H P cells free rest links chunks m) {q : Word × Nat}
    (mem : c ∈ rest :: (free ++ cells)) (part : Part q (P, 200)) : Apart q c :=
  (h.beside mem _ (.head _)).mono part

/-- A word of the object that a step leaves alone. -/
theorem PoolHeld.word_kept (h : PoolHeld p H P cells free rest links chunks m)
    (step : Since H [] T k m heap) (off : Sparing P cells links chunks X T) (fit : o + 8 ≤ 200)
    (gap : ∀ x ∈ X, Apart x (P + BitVec.ofNat 64 o, 8)) :
    readLE heap (P + BitVec.ofNat 64 o) 8 = readLE m (P + BitVec.ofNat 64 o) 8 :=
  read_copied (h.kept step off (.head _) (part_slice fit) gap)

/-- The size of a chunk does not change. -/
theorem PoolHeld.size_kept (h : PoolHeld p H P cells free rest links chunks m)
    (step : Since H [] T k m heap) (off : Sparing P cells links chunks X T)
    (gap : ∀ x ∈ X, Apart x (P + BitVec.ofNat 64 0, 8)) : readLE heap P 8 = 262144#64 := by
  have := h.word_kept step off (o := 0) (by omega) gap
  rw [BitVec.add_zero] at this
  exact this.trans h.size

/-- A range without bytes. -/
theorem apart_none {a : Word} : Apart (a, 0) c := fun _ hit => absurd hit (Nat.not_lt_zero _)

/-- The free lists after a step that changes only the object, and there none of the heads. -/
theorem PoolHeld.lists_kept (h : PoolHeld p H P cells free rest links chunks m)
    (step : Since H [] T k m heap) (off : Sparing P cells links chunks X T)
    (own : ∀ x ∈ X, ∀ c ∈ free, Apart x c) (heads : ∀ x ∈ X, ∀ j < 19, Apart x (headOf P j)) :
    ∀ j < 19, Chained heap (P + BitVec.ofNat 64 (32 + 8 * j)) (cellsOf free (8 * j)) :=
  fun j lt => h.list_kept step off lt (fun x mem => heads x mem j lt) fun c mem _ le x inside =>
    (own x inside c mem).mono_right (Part.head le)

end BtcLean.Impl.ISA.RV64.Chain
