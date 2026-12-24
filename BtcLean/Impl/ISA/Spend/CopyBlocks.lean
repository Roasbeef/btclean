import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # The four blocks of a copied transaction

  shallowCopyTx gives the copy its own two tables of pointers and two arrays
  of records. The copy shares the script bytes with the original. Both 64-bit
  targets use the same layout.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The addresses of a copy. -/
structure CopyBlocks where
  /-- The table of input pointers. -/
  ins : Word
  /-- The table of output pointers. -/
  outs : Word
  /-- The input records. -/
  inRow : Word
  /-- The output records. -/
  outRow : Word

/-- The four ranges of a copy with the given numbers of inputs and outputs. -/
def CopyBlocks.ranges (b : CopyBlocks) (numIn numOut : Nat) : List (Word × Nat) :=
  [(b.ins, 8 * numIn), (b.outs, 8 * numOut), (b.inRow, 96 * numIn), (b.outRow, 32 * numOut)]

end BtcLean.Impl.ISA.Spend
