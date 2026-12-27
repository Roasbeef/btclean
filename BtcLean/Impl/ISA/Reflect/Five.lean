import BtcLean.Impl.ISA.Reflect.Named

/-!
  # Five named words in memory

  SHA-1 and RIPEMD-160 have five chaining words. They fill two cells and a
  half.

  Checked claims:

  * the cells describe the memory if each expression has the value of its word,
    and conversely
-/

namespace BtcLean.Impl.ISA.Reflect

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- Cells with five expressions. -/
def five (f : Nat → Expr) (first : Nat) : List Cell :=
  pairs f first 2 ++ [.pair (.some (f (first + 4))) .none]

variable {t : Table} {A : Assignment} {first : Nat} {m : Memory} {a : Word}

private theorem low_half (m : Memory) (a : Word) :
    (readLE m a 8).truncate 32 = (readLE m a 4).truncate 32 := by
  simp only [readLE]
  bv_decide

/-- Cells with five words describe the memory if each expression has the value of its word,
and conversely. -/
theorem five_holds {f : Nat → Expr} : (∀ j < 3,
    (nth Cells.unknown j (five f first)).Holds t A
      (readLE m (a + BitVec.ofNat 64 (8 * j)) 8)) ↔
    ∀ i < 5, (readLE m (a + BitVec.ofNat 64 (4 * i)) 4).truncate 32 =
      A.den t (f (first + i)) := by
  have front : (∀ j < 2, (nth Cells.unknown j (five f first)).Holds t A
      (readLE m (a + BitVec.ofNat 64 (8 * j)) 8)) ↔
      ∀ i < 4, (readLE m (a + BitVec.ofNat 64 (4 * i)) 4).truncate 32 =
        A.den t (f (first + i)) := by
    rw [show (4 : Nat) = 2 * 2 from rfl, ← pairs_holds]
    refine forall₂_congr fun j lt => ?_
    match j, lt with
    | 0, _ | 1, _ => exact Iff.rfl
  have last : (nth Cells.unknown 2 (five f first)).Holds t A
      (readLE m (a + BitVec.ofNat 64 (8 * 2)) 8) ↔
      (readLE m (a + BitVec.ofNat 64 (4 * 4)) 4).truncate 32 = A.den t (f (first + 4)) := by
    change (readLE m (a + BitVec.ofNat 64 16) 8).truncate 32 = _ ∧ True ↔ _
    rw [low_half, and_true]
  constructor
  · intro h i lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact front.mp (fun j lt => h j (by omega)) i lt
    · exact last.mp (h 2 (by decide))
  · intro h j lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact front.mpr (fun i lt => h i (by omega)) j lt
    · exact last.mpr (h 4 (by decide))

end BtcLean.Impl.ISA.Reflect
