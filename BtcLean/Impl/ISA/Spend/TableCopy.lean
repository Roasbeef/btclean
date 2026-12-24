import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # An array of records with a table of pointers

  shallowCopyTx copies each input and each output into one new array and
  stores the address of the copy in a table of pointers. Both loops have the
  same shape, so this module names their addresses once.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An array of records and the table of pointers to them. -/
structure TableCopy where
  /-- The array of records. -/
  rows : Word
  /-- The table of pointers. -/
  table : Word
  /-- The size of a record. -/
  width : Nat
  /-- The number of records. -/
  size : Nat
  /-- The originals. -/
  src : Nat → Word

namespace TableCopy

/-- The address of a copy. -/
def row (c : TableCopy) (j : Nat) : Word := rowAt c.rows c.width j

/-- The address of a pointer. -/
def slot (c : TableCopy) (j : Nat) : Word := c.table + word (8 * j)

/-- The two arrays. -/
def writes (c : TableCopy) : List (Word × Nat) :=
  [(c.rows, c.width * c.size), (c.table, 8 * c.size)]

end TableCopy

end BtcLean.Impl.ISA.Spend
