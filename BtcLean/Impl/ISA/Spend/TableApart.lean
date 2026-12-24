import BtcLean.Impl.ISA.Spend.TableCopy

/-!
  # The distances of a copied array of records

  The array and the table do not wrap or overlap, and the originals lie
  outside both.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

namespace TableCopy

/-- The arrays do not wrap or overlap, and the originals lie elsewhere. -/
structure Apart (c : TableCopy) : Prop where
  /-- The records do not wrap. -/
  rows : c.width * c.size ≤ 2 ^ 64
  /-- The table does not wrap. -/
  table : 8 * c.size ≤ 2 ^ 64
  /-- The arrays do not overlap. -/
  gap : DisjointRead c.rows (c.width * c.size) c.table (8 * c.size)
  /-- Each original lies outside both. -/
  src : ∀ j < c.size, Clear c.writes (c.src j) c.width

end TableCopy

end BtcLean.Impl.ISA.Spend
