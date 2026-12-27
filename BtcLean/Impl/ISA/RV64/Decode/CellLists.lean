import BtcLean.Impl.ISA.RV64.Decode.Copied

/-!
  # The slices of the copy loops

  The function copies the script of an input, then the items of its witness. Behind the last
  input it copies the output scripts.

  Checked claims:

  * `mem_itemCells`, `mem_inputCells`, `mem_outputCells`: the members of the lists.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)

variable {A B d : Word} {D : Nat → Word} {n : Nat → Nat} {x : Nat → List UInt8}
  {y : Nat → Nat → List UInt8} {c : Word × List UInt8}

/-- The slices of `m` witness items from item `j`. -/
def itemCells (d : Word) (x : Nat → List UInt8) (j : Nat) : Nat → List (Word × List UInt8)
  | 0 => []
  | m + 1 => (d + BitVec.ofNat 64 (24 * j), x j) :: itemCells d x (j + 1) m

/-- The slices of `m` inputs from input `i`. -/
def inputCells (A : Word) (x : Nat → List UInt8) (D : Nat → Word) (n : Nat → Nat)
    (y : Nat → Nat → List UInt8) (i : Nat) : Nat → List (Word × List UInt8)
  | 0 => []
  | m + 1 => (A + BitVec.ofNat 64 (96 * i) + 40#64, x i) :: (itemCells (D i) (y i) 0 (n i) ++
      inputCells A x D n y (i + 1) m)

/-- The slices of `m` outputs from output `i`. -/
def outputCells (B : Word) (x : Nat → List UInt8) (i : Nat) : Nat → List (Word × List UInt8)
  | 0 => []
  | m + 1 => (B + BitVec.ofNat 64 (32 * i) + 8#64, x i) :: outputCells B x (i + 1) m

/-- The slices of witness items. -/
theorem mem_itemCells {j m : Nat} : c ∈ itemCells d x j m ↔
    ∃ t, j ≤ t ∧ t < j + m ∧ c = (d + BitVec.ofNat 64 (24 * t), x t) := by
  induction m generalizing j with
  | zero => simp only [itemCells, List.not_mem_nil, false_iff]; omega
  | succ m next =>
    rw [itemCells, List.mem_cons, next]
    constructor
    · rintro (rfl | ⟨t, low, high, rfl⟩)
      · exact ⟨j, by omega, by omega, rfl⟩
      · exact ⟨t, by omega, by omega, rfl⟩
    · rintro ⟨t, low, high, rfl⟩
      rcases Nat.eq_or_lt_of_le low with rfl | low
      · exact .inl rfl
      · exact .inr ⟨t, low, by omega, rfl⟩

/-- The slices of outputs. -/
theorem mem_outputCells {i m : Nat} : c ∈ outputCells B x i m ↔
    ∃ t, i ≤ t ∧ t < i + m ∧ c = (B + BitVec.ofNat 64 (32 * t) + 8#64, x t) := by
  induction m generalizing i with
  | zero => simp only [outputCells, List.not_mem_nil, false_iff]; omega
  | succ m next =>
    rw [outputCells, List.mem_cons, next]
    constructor
    · rintro (rfl | ⟨t, low, high, rfl⟩)
      · exact ⟨i, by omega, by omega, rfl⟩
      · exact ⟨t, by omega, by omega, rfl⟩
    · rintro ⟨t, low, high, rfl⟩
      rcases Nat.eq_or_lt_of_le low with rfl | low
      · exact .inl rfl
      · exact .inr ⟨t, low, by omega, rfl⟩

/-- The slices of inputs. -/
theorem mem_inputCells {i m : Nat} : c ∈ inputCells A x D n y i m ↔
    ∃ t, i ≤ t ∧ t < i + m ∧ (c = (A + BitVec.ofNat 64 (96 * t) + 40#64, x t) ∨
      c ∈ itemCells (D t) (y t) 0 (n t)) := by
  induction m generalizing i with
  | zero => simp only [inputCells, List.not_mem_nil, false_iff]; omega
  | succ m next =>
    rw [inputCells, List.mem_cons, List.mem_append, next]
    constructor
    · rintro (rfl | item | ⟨t, low, high, one⟩)
      · exact ⟨i, by omega, by omega, .inl rfl⟩
      · exact ⟨i, by omega, by omega, .inr item⟩
      · exact ⟨t, by omega, by omega, one⟩
    · rintro ⟨t, low, high, one⟩
      rcases Nat.eq_or_lt_of_le low with rfl | low
      · exact one.imp id .inl
      · exact .inr (.inr ⟨t, low, by omega, one⟩)

end BtcLean.Impl.ISA.RV64.Decode
