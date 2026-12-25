import BtcLean.Impl.ISA.Core.StackRows

/-!
  # A new row in the middle of a stack

  An insertion can put the new element below elements that are already on
  the stack. The headers above it move one place further.

  Checked claims:
  * The headers below the new row, the new row and the headers above it
    together are the headers of the new stack.
  * The new stack has the blocks of the old one and those of the new row.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The rows with a new one at place `i`. -/
def insertRow (rows : List StackRow) (i : Nat) (row : StackRow) : List StackRow :=
  rows.take i ++ row :: rows.drop i

variable {m : Memory} {out : Word} {rows xs ys : List StackRow} {row : StackRow} {i : Nat}

/-- There is one more row. -/
theorem insertRow_length (le : i ≤ rows.length) :
    (insertRow rows i row).length = rows.length + 1 := by
  simp only [insertRow, List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-- A new row at the end. -/
theorem insertRow_end : insertRow rows rows.length row = rows ++ [row] := by
  simp [insertRow]

/-- A new row below the last rows. -/
theorem insertRow_append : insertRow (xs ++ ys) xs.length row = xs ++ row :: ys := by
  simp [insertRow]

/-- Every row is the new one or an old one. -/
theorem insertRow_mem {r : StackRow} (mem : r ∈ insertRow rows i row) : r = row ∨ r ∈ rows := by
  rcases List.mem_append.mp mem with mem | mem
  · exact .inr (List.mem_of_mem_take mem)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl rfl
    · exact .inr (List.mem_of_mem_drop mem)

/-- The blocks of the rows do not depend on the place of the new one. -/
theorem rowBlocks_insert (rows : List StackRow) (i : Nat) (row : StackRow) :
    (rowBlocks (insertRow rows i row)).Perm (row.blocks ++ rowBlocks rows) := by
  have split : rowBlocks rows = rowBlocks (rows.take i) ++ rowBlocks (rows.drop i) := by
    rw [rowBlocks, rowBlocks, rowBlocks, ← List.flatMap_append, List.take_append_drop]
  rw [split]
  simp only [insertRow, rowBlocks, List.flatMap_append, List.flatMap_cons]
  exact List.perm_append_comm_assoc _ _ _

private theorem further (n i : Nat) : out + word (24 * n) + word (24 * i) =
    out + word (24 * (n + i)) := by
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, ← Nat.mul_add]

/-- The first rows. -/
theorem RowsAt.front (h : RowsAt m out rows) (i : Nat) : RowsAt m out (rows.take i) := by
  intro j lt
  rw [List.getElem_take]
  exact h j (lt_of_lt_of_le lt (List.length_take_le' _ _))

/-- The rows behind them. -/
theorem RowsAt.behind (h : RowsAt m out rows) (i : Nat) :
    RowsAt m (out + word (24 * i)) (rows.drop i) := by
  intro j lt
  rw [List.getElem_drop, further]
  exact h (i + j) (by rw [List.length_drop] at lt; omega)

/-- Rows that follow each other. -/
theorem RowsAt.append (h : RowsAt m out xs) (h' : RowsAt m (out + word (24 * xs.length)) ys) :
    RowsAt m out (xs ++ ys) := by
  intro j lt
  by_cases before : j < xs.length
  · rw [List.getElem_append_left before]
    exact h j before
  · rw [List.getElem_append_right (by omega)]
    have at_ := h' (j - xs.length) (by rw [List.length_append] at lt; omega)
    rwa [further, Nat.add_sub_cancel' (by omega)] at at_

/-- One row and the rows behind it. -/
theorem RowsAt.cons (new : row.At m out) (h : RowsAt m (out + word (24 * 1)) xs) :
    RowsAt m out (row :: xs) :=
  RowsAt.append (xs := [row]) (fun j lt => by
    obtain rfl : j = 0 := by simpa using lt
    simpa [word] using new) h

/-- The three parts of the new stack. -/
theorem RowsAt.insert (le : i ≤ rows.length) (front : RowsAt m out (rows.take i))
    (new : row.At m (out + word (24 * i)))
    (behind : RowsAt m (out + word (24 * (i + 1))) (rows.drop i)) :
    RowsAt m out (insertRow rows i row) := by
  have len : (rows.take i).length = i := by rw [List.length_take]; omega
  refine front.append ?_
  rw [len]
  exact RowsAt.cons new (by rw [further]; exact behind)

end BtcLean.Impl.ISA.Core
