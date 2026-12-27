import BtcLean.Impl.ISA.RV64.Chain.Connect.SpentOutputs
import BtcLean.Impl.ISA.RV64.Chain.Connect.UndoRows

/-!
# The blocks of `ConnectBlock`

The function requests blocks for three vectors: the undo data, the data for the script checks and
the heights of the spent coins. The first two have entries with blocks of their own.

Checked claims:

* `RunOwn.mem_ranges`: the blocks in the list.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The blocks of the function at some time in the loop. -/
structure RunOwn where
  /-- The start of the vector with the undo data. -/
  undo : Word
  /-- The start of the vector with the data for the script checks. -/
  data : Word
  /-- The number of transactions. -/
  count : Nat
  /-- The start of the vector of heights. -/
  heights : Word
  /-- Its block has room for so many heights. -/
  room : Nat
  /-- The entries of the undo data. -/
  rows : List (Word × List (Coin × Word))
  /-- The blocks of the data for the script checks, for each transaction so far. -/
  spent : List (List (Word × Nat))

/-- The block of the vector with the undo data. -/
abbrev RunOwn.undoBlock (o : RunOwn) : Word × Nat := (o.undo, 24 * (o.count - 1))

/-- The block of the vector with the data for the script checks. -/
abbrev RunOwn.dataBlock (o : RunOwn) : Word × Nat := (o.data, 296 * o.count)

/-- The block of the vector of heights. -/
abbrev RunOwn.heightBlock (o : RunOwn) : Word × Nat := (o.heights, 4 * o.room)

/-- The blocks apart from that of the heights. -/
def RunOwn.others (o : RunOwn) : List (Word × Nat) :=
  o.undoBlock :: o.dataBlock :: (undoOwn o.rows ++ o.spent.flatten)

/-- All blocks. A block that the function does not need has the size zero. -/
def RunOwn.ranges (o : RunOwn) : List (Word × Nat) := o.heightBlock :: o.others

/-- The blocks in the list. -/
theorem RunOwn.mem_ranges {o : RunOwn} {g : Word × Nat} : g ∈ o.ranges ↔ g = o.heightBlock ∨
    g = o.undoBlock ∨ g = o.dataBlock ∨ g ∈ undoOwn o.rows ∨ g ∈ o.spent.flatten := by
  simp only [RunOwn.ranges, RunOwn.others, List.mem_cons, List.mem_append]

/-- The blocks in the list without the heights. -/
theorem RunOwn.mem_others {o : RunOwn} {g : Word × Nat} : g ∈ o.others ↔ g = o.undoBlock ∨
    g = o.dataBlock ∨ g ∈ undoOwn o.rows ∨ g ∈ o.spent.flatten := by
  simp only [RunOwn.others, List.mem_cons, List.mem_append]

end BtcLean.Impl.ISA.RV64.Chain
