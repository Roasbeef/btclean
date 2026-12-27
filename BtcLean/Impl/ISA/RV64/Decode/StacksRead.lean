import BtcLean.Impl.ISA.RV64.Decode.CutAny
import BtcLean.Impl.ISA.RV64.Decode.ItemsRead
import BtcLean.Transaction.Tx

/-!
  # The witnesses that btcd has read

  Every input has an array of items of its own. The slice of this array is in the
  structure of the input.

  Checked claims:

  * `StacksRead.same`: stores to other places keep the witnesses.
  * `StacksRead.snoc`: one more witness.
  * `stackRanges_snoc`: the array of one more witness is the last range.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open Go

/-- The slice of the witness of input `j` in the array at `A`. -/
def stackCell (A : Word) (j : Nat) : Word × Nat := (A + BitVec.ofNat 64 (96 * j) + 64#64, 24)

/-- The arrays of the items of all witnesses `ws`. The array of witness `j` is at `D j`. -/
def stackRanges (D : Nat → Word) (ws : List WitnessStack) : List (Word × Nat) :=
  ws.mapIdx fun j w => (D j, 24 * w.val.length)

/-- The inputs at `A` have the witnesses `ws`. The array of witness `j` is at `D j`, and
the bytes of its item `i` are at `Q j i`, inside the ranges `K`. -/
structure StacksRead (G : Program) (m : Memory) (A : Word) (K : List (Word × Nat))
    (ws : List WitnessStack) (D : Nat → Word) (Q : Nat → Nat → Word) : Prop where
  /-- The addresses of the arrays. -/
  ptr : ∀ j < ws.length, readLE m (A + BitVec.ofNat 64 (96 * j) + 64#64) 8 = D j
  /-- The numbers of items. -/
  len : ∀ j, ∀ lt : j < ws.length,
    readLE m (A + BitVec.ofNat 64 (96 * j) + 72#64) 8 = BitVec.ofNat 64 ws[j].val.length
  /-- The capacities. -/
  cap : ∀ j, ∀ lt : j < ws.length,
    readLE m (A + BitVec.ofNat 64 (96 * j) + 80#64) 8 = BitVec.ofNat 64 ws[j].val.length
  /-- The program may write the arrays. -/
  rows : ∀ j, ∀ lt : j < ws.length,
    Owned G.p.readable G.p.writable 8 (D j, 24 * ws[j].val.length)
  /-- The items. -/
  items : ∀ j, ∀ lt : j < ws.length, ItemsRead G m (D j) K ws[j].val (Q j)

variable {G : Program} {m heap : Memory} {A d : Word} {K K' : List (Word × Nat)}
  {ws : List WitnessStack} {w : WitnessStack} {D : Nat → Word} {Q : Nat → Nat → Word}
  {ps : Nat → Word}

/-- The slice has 24 bytes behind the first 64 bytes of the input. -/
theorem stackCell_eq (j : Nat) : stackCell A j = (A + BitVec.ofNat 64 (96 * j + 64), 24) := by
  rw [stackCell, BitVec.ofNat_add, BitVec.add_assoc]

/-- Stores to other places keep the witnesses. -/
theorem StacksRead.same (h : StacksRead G m A K ws D Q)
    (one : ∀ j < ws.length, Same (stackCell A j) m heap)
    (two : ∀ q ∈ stackRanges D ws, Same q m heap) (three : ∀ u ∈ K, Same u m heap)
    (sub : Inside K K') : StacksRead G heap A K' ws D Q where
  ptr j lt := by
    have cell := one j lt
    unfold stackCell at cell
    exact (cell.read (by region)).trans (h.ptr j lt)
  len j lt := by
    have cell := one j lt
    unfold stackCell at cell
    exact (cell.read (by region)).trans (h.len j lt)
  cap j lt := by
    have cell := one j lt
    unfold stackCell at cell
    exact (cell.read (by region)).trans (h.cap j lt)
  rows := h.rows
  items j lt := (h.items j lt).same
    (two _ (List.mem_mapIdx.mpr ⟨j, lt, rfl⟩)) three sub

/-- The array of one more witness is the last range. -/
theorem stackRanges_snoc : stackRanges (fun j => if j < ws.length then D j else d) (ws ++ [w]) =
    stackRanges D ws ++ [(d, 24 * w.val.length)] := by
  unfold stackRanges
  rw [List.mapIdx_append]
  congr 1
  · refine List.ext_getElem (by simp) fun j one two => ?_
    rw [List.length_mapIdx] at one
    simp only [List.getElem_mapIdx, ite_eq_left one]
  · simp

/-- One more witness. -/
theorem StacksRead.snoc (h : StacksRead G m A K ws D Q)
    (ptr : readLE m (A + BitVec.ofNat 64 (96 * ws.length) + 64#64) 8 = d)
    (len : readLE m (A + BitVec.ofNat 64 (96 * ws.length) + 72#64) 8 =
      BitVec.ofNat 64 w.val.length)
    (cap : readLE m (A + BitVec.ofNat 64 (96 * ws.length) + 80#64) 8 =
      BitVec.ofNat 64 w.val.length)
    (rows : Owned G.p.readable G.p.writable 8 (d, 24 * w.val.length))
    (items : ItemsRead G m d K w.val ps) :
    StacksRead G m A K (ws ++ [w]) (fun j => if j < ws.length then D j else d)
      fun j => if j < ws.length then Q j else ps := by
  have few {j : Nat} (lt : j < (ws ++ [w]).length) : j < ws.length ∨ j = ws.length := by
    rw [List.length_append, List.length_singleton] at lt
    omega
  constructor
  · intro j lt
    rcases few lt with low | rfl
    · simpa only [ite_eq_left low] using h.ptr j low
    · simpa using ptr
  · intro j lt
    rcases few lt with low | rfl
    · simpa only [List.getElem_append_left low] using h.len j low
    · simpa using len
  · intro j lt
    rcases few lt with low | rfl
    · simpa only [List.getElem_append_left low] using h.cap j low
    · simpa using cap
  · intro j lt
    rcases few lt with low | rfl
    · simpa only [ite_eq_left low, List.getElem_append_left low] using h.rows j low
    · simpa using rows
  · intro j lt
    rcases few lt with low | rfl
    · simpa only [ite_eq_left low, List.getElem_append_left low] using h.items j low
    · simpa using items

end BtcLean.Impl.ISA.RV64.Decode
