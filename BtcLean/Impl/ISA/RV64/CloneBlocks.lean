import BtcLean.Impl.ISA.RV64.CloneEntry

/-!
  # The four blocks of a copied transaction

  The copy has its own two tables of pointers and two arrays of records. It
  shares the script bytes with the original.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (rowAt)
open BtcLean.Impl.ISA.Spend.TxRead

/-- The addresses of a copy. -/
structure Blocks where
  /-- The table of input pointers. -/
  ins : Word
  /-- The table of output pointers. -/
  outs : Word
  /-- The input records. -/
  inRow : Word
  /-- The output records. -/
  outRow : Word

/-- The four ranges of a copy with the given numbers of inputs and outputs. -/
def Blocks.ranges (b : Blocks) (numIn numOut : Nat) : List (Word × Nat) :=
  [(b.ins, 8 * numIn), (b.outs, 8 * numOut), (b.inRow, 96 * numIn), (b.outRow, 32 * numOut)]

end BtcLean.Impl.ISA.RV64.Clone
