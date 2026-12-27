import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.RV64.Decode.CellLists
import BtcLean.Impl.ISA.RV64.Decode.CutAny

/-!
  # The slices of the copy loops do not meet

  Checked claims:

  * `itemCells_apart`, `inputCells_apart`, `outputCells_apart`: the slices of a list are at
    different places.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {A B d a : Word} {D : Nat → Word} {c : Nat → Nat} {x : Nat → List UInt8}
  {y : Nat → Nat → List UInt8} {N n o : Nat} {q : Word × Nat}

/-- These slices do not meet. -/
abbrev CellsApart (cs : List (Word × List UInt8)) : Prop :=
  cs.Pairwise fun a b => Apart (a.1, 24) (b.1, 24)

/-- A part of a range does not meet what the range does not meet. -/
theorem apart_part (h : Apart q (a, N)) (fit : o + n ≤ N) :
    Apart q (a + BitVec.ofNat 64 o, n) := fun x one two =>
  h x one (RV64.Chain.part_slice fit x two)

/-- Parts of ranges that do not meet. -/
theorem apart_parts {b : Word} {M k l : Nat} (h : Apart (a, N) (b, M)) (fit : o + n ≤ N)
    (fit' : k + l ≤ M) : Apart (a + BitVec.ofNat 64 o, n) (b + BitVec.ofNat 64 k, l) :=
  (apart_part (apart_part h fit').symm fit).symm

/-- The slices of witness items. -/
theorem itemCells_apart {j m : Nat} (fit : j + m ≤ N) (small : 24 * N < 2 ^ 63) :
    CellsApart (itemCells d x j m) := by
  induction m generalizing j with
  | zero => exact .nil
  | succ m next =>
    refine List.pairwise_cons.mpr ⟨fun b mem => ?_, next (by omega)⟩
    obtain ⟨t, low, high, rfl⟩ := mem_itemCells.mp mem
    exact parts_apart (n := 24 * N) (by omega) (by omega) small (.inl (by omega))

/-- The slices of outputs. -/
theorem outputCells_apart {i m : Nat} (fit : i + m ≤ N) (small : 32 * N < 2 ^ 63) :
    CellsApart (outputCells B x i m) := by
  induction m generalizing i with
  | zero => exact .nil
  | succ m next =>
    refine List.pairwise_cons.mpr ⟨fun b mem => ?_, next (by omega)⟩
    obtain ⟨t, low, high, rfl⟩ := mem_outputCells.mp mem
    dsimp only
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact parts_apart (n := 32 * N) (by omega) (by omega) small (.inl (by omega))

/-- The slices of inputs. -/
theorem inputCells_apart {i m : Nat} (fit : i + m ≤ N) (small : 96 * N < 2 ^ 63)
    (few : ∀ t < N, 24 * c t < 2 ^ 63) (one : ∀ t < N, Apart (D t, 24 * c t) (A, 96 * N))
    (two : ∀ i t, i < t → t < N → Apart (D i, 24 * c i) (D t, 24 * c t)) :
    CellsApart (inputCells A x D c y i m) := by
  induction m generalizing i with
  | zero => exact .nil
  | succ m next =>
    rw [inputCells]
    refine List.pairwise_cons.mpr ⟨fun b mem => ?_, List.pairwise_append.mpr
      ⟨itemCells_apart (N := c i) (by omega) (few i (by omega)), next (by omega),
        fun a mem b mem' => ?_⟩⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨u, -, high, rfl⟩ := mem_itemCells.mp mem
        dsimp only
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (apart_parts (one i (by omega)) (by omega) (by omega)).symm
      obtain ⟨t, low, high, rfl | mem⟩ := mem_inputCells.mp mem
      · dsimp only
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact parts_apart (n := 96 * N) (by omega) (by omega) small (.inl (by omega))
      · obtain ⟨u, -, high, rfl⟩ := mem_itemCells.mp mem
        dsimp only
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (apart_parts (one t (by omega)) (by omega) (by omega)).symm
    · obtain ⟨u, -, high, rfl⟩ := mem_itemCells.mp mem
      obtain ⟨t, low, high, rfl | mem⟩ := mem_inputCells.mp mem'
      · dsimp only
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact apart_parts (one i (by omega)) (by omega) (by omega)
      · obtain ⟨u, -, high, rfl⟩ := mem_itemCells.mp mem
        exact apart_parts (two i t (by omega) (by omega)) (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.Decode
