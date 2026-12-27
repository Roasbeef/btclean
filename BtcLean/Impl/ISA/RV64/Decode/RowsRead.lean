import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.RV64.Decode.OwnMove
import BtcLean.Impl.ISA.RV64.Decode.RecordOut

/-!
  # The records that btcd's transaction reader has read

  The reader has an array of records and an array of pointers to them. The scripts of
  the records are in the script buffer.

  Checked claims:

  * `elem_owned`: the program may write each element of an array.
  * `zeros_same`: stores to other places keep zeros.
  * `RowsRead.same`: stores to other places keep the records.
  * `RowsRead.snoc`: one more record.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {α : Type} {size : Nat} {fields : Word → Memory → Word → α → Prop}
  {script : α → List UInt8} {m heap : Memory} {A P p : Word} {K K' : List (Word × Nat)}
  {xs : List α} {x : α} {ps : Nat → Word}

/-- An element of an array of aligned records. -/
theorem elem_owned {read write : Word → Prop} {n j : Nat}
    (h : Owned read write 8 (A, 8 * size * n)) (lt : j < n) :
    Owned read write 8 (A + BitVec.ofNat 64 (8 * size * j), 8 * size) := by
  have fit : 8 * size * j + 8 * size ≤ 8 * size * n := Nat.mul_le_mul_left (8 * size) lt
  refine ⟨⟨?_, h.read.field _ _ fit⟩, h.write.field _ _ fit⟩
  have low := h.aligned
  dsimp only at low
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_assoc]
  omega

/-- Stores to other places keep zeros. -/
theorem zeros_same {a : Word} {n : Nat} (h : Zeros m a n) (same : Same (a, n) m heap) :
    Zeros heap a n := fun i lt => (same.byte lt).trans (h i lt)

/-- The array at `A` has the records `xs`, and the array at `P` has their addresses.
The script of record `j` is at `ps j`, inside the ranges `K`. -/
structure RowsRead (size : Nat) (fields : Word → Memory → Word → α → Prop)
    (script : α → List UInt8) (m : Memory) (A P : Word) (K : List (Word × Nat)) (xs : List α)
    (ps : Nat → Word) : Prop where
  /-- The records. -/
  items : ∀ j, ∀ lt : j < xs.length, fields (A + BitVec.ofNat 64 (size * j)) m (ps j) xs[j]
  /-- The places of the scripts. -/
  inside : ∀ j, ∀ lt : j < xs.length, Inside [(ps j, (script xs[j]).length)] K
  /-- The pointers. -/
  ptrs : ∀ j < xs.length,
    readLE m (P + BitVec.ofNat 64 (8 * j)) 8 = A + BitVec.ofNat 64 (size * j)

/-- A record only depends on its own bytes and on its script. -/
def Framed (size : Nat) (fields : Word → Memory → Word → α → Prop)
    (script : α → List UInt8) : Prop :=
  ∀ a p x m heap, fields a m p x → Same (a, size) m heap → Same (p, (script x).length) m heap →
    fields a heap p x

/-- Bytes inside unchanged ranges are unchanged. -/
theorem same_inside {q : Word × Nat} (inside : Inside [q] K) (same : ∀ u ∈ K, Same u m heap) :
    Same q m heap := fun x hit => by
  obtain ⟨u, mem, other⟩ := inside q (.head _) x hit
  exact same u mem x other

/-- Stores to other places keep the records. -/
theorem RowsRead.same (h : RowsRead size fields script m A P K xs ps)
    (frame : Framed size fields script) (one : Same (A, size * xs.length) m heap)
    (two : Same (P, 8 * xs.length) m heap) (three : ∀ u ∈ K, Same u m heap)
    (sub : Inside K K') : RowsRead size fields script heap A P K' xs ps where
  items j lt := frame _ _ _ _ _ (h.items j lt) (fun x hit => one x
    (RV64.Chain.part_slice (Nat.mul_le_mul_left size (Nat.succ_le_of_lt lt)) x hit))
      (same_inside (h.inside j lt) three)
  inside j lt q mem x hit := by
    obtain ⟨u, at_, other⟩ := h.inside j lt q mem x hit
    exact sub u at_ x other
  ptrs j lt := (two.read (RV64.Chain.part_slice (Nat.mul_le_mul_left 8
    (Nat.succ_le_of_lt lt)))).trans (h.ptrs j lt)

/-- One more record. -/
theorem RowsRead.snoc (h : RowsRead size fields script m A P K xs ps)
    (item : fields (A + BitVec.ofNat 64 (size * xs.length)) m p x)
    (inside : Inside [(p, (script x).length)] K)
    (ptr : readLE m (P + BitVec.ofNat 64 (8 * xs.length)) 8 =
      A + BitVec.ofNat 64 (size * xs.length)) :
    RowsRead size fields script m A P K (xs ++ [x])
      fun j => if j < xs.length then ps j else p := by
  have few {j : Nat} (lt : j < (xs ++ [x]).length) : j < xs.length ∨ j = xs.length := by
    rw [List.length_append, List.length_singleton] at lt
    omega
  constructor
  · intro j lt
    rcases few lt with low | rfl
    · simpa only [ite_eq_left low, List.getElem_append_left low] using h.items j low
    · simpa using item
  · intro j lt
    rcases few lt with low | rfl
    · simpa only [ite_eq_left low, List.getElem_append_left low] using h.inside j low
    · simpa using inside
  · intro j lt
    rcases few lt with low | rfl
    · exact h.ptrs j low
    · exact ptr

end BtcLean.Impl.ISA.RV64.Decode
