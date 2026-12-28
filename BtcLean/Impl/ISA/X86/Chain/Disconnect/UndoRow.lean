import BtcLean.Impl.ISA.RV64.Chain.Coins.UndoAt

/-!
# The undo data of one transaction

The undo data of a block has one vector of coins for each transaction after the coinbase. A
row names the block of such a vector, its capacity, and each coin with the address of its
script.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain (undoRanges)

/-- The vector of the coins that a transaction has spent. -/
structure UndoRow where
  /-- The block of the coins. -/
  data : Word
  /-- The number of coins that the block has room for. -/
  cap : Nat
  /-- The coins, each with the address of its script. -/
  coins : List (Coin × Word)

/-- The block of the coins and the blocks of their scripts. -/
def UndoRow.ranges (row : UndoRow) : List (Word × Nat) :=
  undoRanges row.data row.cap row.coins

/-- All blocks of the undo data whose vector is at `b` with room for `cap` rows. -/
def undoDataRanges (b : Word) (cap : Nat) (rows : List UndoRow) : List (Word × Nat) :=
  (b, 24 * cap) :: rows.flatMap UndoRow.ranges

end BtcLean.Impl.ISA.X86.Chain
