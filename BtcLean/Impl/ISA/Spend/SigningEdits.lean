import BtcLean.Impl.ISA.Spend.SigningCopy

/-!
  # The three edits of a record in calcSignatureHash

  The routine installs the script code in one input, blanks some outputs and
  clears some sequences. Each edit is a step of a loop over an array of
  records. Both 64-bit targets write the same words in the same order.

  Checked claims:
  * Each edit writes only its own record.
-/

namespace BtcLean.Impl.ISA.Spend.Signing

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)

variable {c : Copy} {m heap : Memory} {i j : Nat} {ptr len cap : Word}

/-- A row lies in its array. -/
theorem row_span {P : Word → Prop} {base : Word} {width n : Nat}
    (all : Span P base (width * n)) (lt : j < n) : Span P (rowAt base width j) width := by
  refine all.field (width * j) width ?_
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

/-- A row of an aligned array is aligned. -/
theorem row_aligned {base : Word} {width : Nat} (even : base.toNat % 8 = 0)
    (step : width % 8 = 0) : (rowAt base width j).toNat % 8 = 0 := by
  have wide : width * j % 8 = 0 := by rw [Nat.mul_mod, step, Nat.zero_mul, Nat.zero_mod]
  rw [rowAt, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- What stays clear of an array stays clear of each row. -/
theorem row_clear {base a : Word} {width n k : Nat} (gap : DisjointRead base (width * n) a k)
    (lt : j < n) : DisjointRead (rowAt base width j) width a k := by
  refine gap.storeField (width * j) width ?_
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ lt

/-- The routine stores the length, the capacity and the pointer of a script in
an input record. -/
def install (m : Memory) (row ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (row + 48) len) (row + 56) cap) (row + 40) ptr

/-- The routine stores the amount -1 and an empty script in an output
record. -/
def blankRecord (m : Memory) (row : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m row (-1)) (row + 16) 0) (row + 24) 0) (row + 8) 0

/-- The step of the first loop. It installs the script in the signed input and
clears the script of every other input. -/
def scriptEdit (c : Copy) (i : Nat) (ptr len cap : Word) (j : Nat) (m : Memory) : Memory :=
  if j = i then install m (c.input j) ptr len cap else install m (c.input j) 0 0 0

/-- The step of the output loop. It blanks an output. -/
def blankEdit (c : Copy) (j : Nat) (m : Memory) : Memory := blankRecord m (c.output j)

/-- The step of the sequence loop. It clears the sequence of every input
except the signed one. -/
def sequenceEdit (c : Copy) (i j : Nat) (m : Memory) : Memory :=
  if j = i then m else storeLE 4 m (c.input j + 88) 0

private theorem writes_keep (row : Word) (m : Memory) :
    Changes [(row, 96)] m (install m row ptr len cap) := by
  unfold install
  have mem : (row, 96) ∈ [(row, 96)] := List.mem_singleton_self _
  exact ((Changes.store (off := 48) mem (by decide) rfl _ _).trans
    (.store (off := 56) mem (by decide) rfl _ _)).trans (.store (off := 40) mem (by decide) rfl _ _)

private theorem writes_point (row x : Word) (same : heap x = m x) :
    install heap row ptr len cap x = install m row ptr len cap x := by
  unfold install
  exact store_point _ _ _ _ (store_point _ _ _ _ (store_point _ _ _ _ same))

private theorem blank_keep (row : Word) (m : Memory) :
    Changes [(row, 32)] m (blankRecord m row) := by
  unfold blankRecord
  have mem : (row, 32) ∈ [(row, 32)] := List.mem_singleton_self _
  exact (((Changes.store (off := 0) mem (by decide) (BitVec.add_zero _).symm _ _).trans
    (.store (off := 16) mem (by decide) rfl _ _)).trans
    (.store (off := 24) mem (by decide) rfl _ _)).trans (.store (off := 8) mem (by decide) rfl _ _)

/-- The script step is local to its record. -/
theorem scriptEdit_local : RowEdit c.inRow 96 (scriptEdit c i ptr len cap) where
  keep j m := by
    unfold scriptEdit
    split <;> exact writes_keep _ _
  point j m heap x same := by
    unfold scriptEdit
    split <;> exact writes_point _ _ same

/-- The output step is local to its record. -/
theorem blankEdit_local : RowEdit c.outRow 32 (blankEdit c) where
  keep j m := blank_keep _ _
  point j m heap x same := by
    unfold blankEdit blankRecord
    exact store_point _ _ _ _ (store_point _ _ _ _ (store_point _ _ _ _ (store_point _ _ _ _ same)))

/-- The sequence step is local to its record. -/
theorem sequenceEdit_local : RowEdit c.inRow 96 (sequenceEdit c i) where
  keep j m := by
    unfold sequenceEdit
    split
    · exact .refl
    exact .store (off := 88) (List.mem_singleton_self _) (by decide) rfl _ _
  point j m heap x same := by
    unfold sequenceEdit
    split
    · exact same
    exact store_point _ _ _ _ same

end BtcLean.Impl.ISA.Spend.Signing
