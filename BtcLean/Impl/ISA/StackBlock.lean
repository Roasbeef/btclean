import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.Access

/-!
  # Ranges at fixed distances from a stack pointer

  All of a routine's own writes fall in one block around its stack
  pointer. The block starts at a fixed offset and covers the stack used
  by its calls and its own frame. The caller's objects lie outside it.

  Checked claims:
  * Distances in the block decide which reads survive which writes.
  * A caller range outside the block survives every write inside it.
-/

namespace BtcLean.Impl.ISA.StackBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)

/-- Ranges at fixed distances from the stack pointer. -/
def spots (sp : Word) (os : List (Word × Nat)) : List (Word × Nat) :=
  os.map fun r => (sp + r.1, r.2)

/-- Every offset range lies in the block with offset `z.1` and size `z.2`. -/
def Within (z : Word × Nat) (os : List (Word × Nat)) : Prop :=
  ∀ r ∈ os, (r.1 - z.1).toNat + r.2 ≤ z.2

instance instDecidableWithin (z : Word × Nat) (os : List (Word × Nat)) :
    Decidable (Within z os) :=
  inferInstanceAs (Decidable (∀ r ∈ os, (r.1 - z.1).toNat + r.2 ≤ z.2))

/-- A caller range overlaps no byte of the block. -/
def Away (z : Word × Nat) (sp a : Word) (n : Nat) : Prop := DisjointRead (sp + z.1) z.2 a n

variable {z : Word × Nat} {ok : Word → Prop} {sp a : Word} {rs os qs : List (Word × Nat)}
  {m heap : Memory} {n : Nat}

/-- The start of an offset range measured from the bottom of the block. -/
theorem rebase (z : Word × Nat) (sp o : Word) :
    sp + z.1 + BitVec.ofNat 64 (o - z.1).toNat = sp + o := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm z.1,
    BitVec.sub_add_cancel]

/-- A caller range is clear of all ranges inside the block. -/
theorem Away.clear (h : Away z sp a n) (fit : Within z os) : Clear (spots sp os) a n := by
  intro r mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  have := h.storeField (o.1 - z.1).toNat o.2 (fit o inside)
  rwa [rebase] at this

/-- Two offset ranges are disjoint for every stack pointer when their
offsets are. -/
theorem clearSpot (sp o : Word) (n : Nat)
    (h : ∀ r ∈ os, ∀ i : Fin n, r.2 ≤ (o + BitVec.ofNat 64 i.val - r.1).toNat) :
    Clear (spots sp os) (sp + o) n := by
  intro r mem
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  exact DisjointRead.atOffsets sp (h q inside)

/-- A bound on the changed ranges can be weakened by comparing offsets. -/
theorem spots_mono (h : Changes (spots sp os) m heap) (sub : ∀ r ∈ os, r ∈ qs) :
    Changes (spots sp qs) m heap := by
  refine h.mono fun r mem => ?_
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨o, sub o inside, rfl⟩

/-- A bound on the changed ranges carries over to ranges that enclose them. -/
theorem spots_cover {os qs : List (Word × Nat)} (h : Changes (spots sp os) m heap)
    (inside : ∀ q ∈ os, ∃ r ∈ qs, (q.1 - r.1).toNat + q.2 ≤ r.2) :
    Changes (spots sp qs) m heap := by
  intro y gap
  refine h y fun q mem => ?_
  obtain ⟨o, listed, rfl⟩ := List.mem_map.mp mem
  obtain ⟨r, own, fits⟩ := inside o listed
  have outside := gap (sp + r.1, r.2) (List.mem_map.mpr ⟨r, own, rfl⟩)
  have apart : DisjointRead (sp + r.1) r.2 y 1 := by
    intro j lt
    obtain rfl : j = 0 := by omega
    simpa using outside
  have := apart.storeField (o.1 - r.1).toNat o.2 fits 0 (by decide)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm r.1,
    BitVec.sub_add_cancel] at this
  simpa using this

/-- A store inside one offset range changes only that range. -/
theorem spotStore {n : Nat} {r : Word × Nat} (mem : r ∈ os)
    (fits : (o - r.1).toNat + n ≤ r.2) (m : Memory) (v : Word) :
    Changes (spots sp os) m (storeLE n m (sp + o) v) := by
  refine Changes.store (List.mem_map.mpr ⟨r, mem, rfl⟩) fits ?_ m v
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm r.1,
    BitVec.sub_add_cancel]

/-- Writes at offsets inside the block change only the block. -/
theorem spots_block {os : List (Word × Nat)} (h : Changes (rs ++ spots sp os) m heap)
    (fit : Within z os) : Changes (rs ++ [(sp + z.1, z.2)]) m heap := by
  intro y gap
  have outside : z.2 ≤ (y - (sp + z.1)).toNat :=
    gap (sp + z.1, z.2) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have zero : y + BitVec.ofNat 64 0 = y := BitVec.add_zero y
  have away : Away z sp y 1 := by
    intro j lt
    obtain rfl : j = 0 := by omega
    rw [zero]
    exact outside
  refine h y fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact gap q (List.mem_append_left _ mem)
  · have := away.clear fit q mem 0 Nat.one_pos
    rwa [zero] at this

/-- A caller range that can be read and lies outside the stack block. -/
def Foreign (ok : Word → Prop) (z : Word × Nat) (sp a : Word) (n : Nat) : Prop :=
  Span ok a n ∧ Away z sp a n

/-- Part of a caller range is a caller range. -/
theorem Foreign.field {a : Word} {n : Nat} (h : Foreign ok z sp a n) (o k : Nat)
    (fits : o + k ≤ n) : Foreign ok z sp (a + BitVec.ofNat 64 o) k :=
  ⟨h.1.field o k fits, DisjointRead.field h.2 o k fits⟩

/-- The start of a caller range. -/
theorem Foreign.head {a : Word} {n : Nat} (h : Foreign ok z sp a n) (k : Nat) (fits : k ≤ n) :
    Foreign ok z sp a k := by
  simpa using h.field 0 k (by omega)

/-- A caller range survives every write in the block. -/
theorem Foreign.keep {os : List (Word × Nat)} {heap : Memory} {a : Word} {n : Nat}
    (h : Foreign ok z sp a n) (keep : Changes (spots sp os) m heap) (fit : Within z os) :
    readLE heap a n = readLE m a n :=
  keep.read (h.2.clear fit)

end BtcLean.Impl.ISA.StackBlock
