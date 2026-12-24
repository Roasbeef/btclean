import BtcLean.Impl.ISA.RV64.DeletionSite
import BtcLean.Impl.ISA.RV64.ExecuteSigningBlankStep
import BtcLean.Impl.ISA.RV64.ExecuteSigningSelectRow
import BtcLean.Impl.ISA.RV64.ExecuteSigningSequenceStep
import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # The addresses of a transaction copy in RV64 calcSignatureHash

  The routine edits a private copy of the transaction. The copy consists of a
  header in the frame, two tables of pointers and two arrays of records.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (signingWrite blankRow)
open BtcLean.Impl.ISA.RV64.Deletion (codeApart)
open BtcLean.Impl.ISA.Spend (rowAt RowEdit store_point)

/-- The addresses and sizes of one working copy. -/
structure Copy where
  /-- The base of the 240-byte frame. -/
  sp : Word
  /-- The table of input pointers. -/
  ins : Word
  /-- The table of output pointers. -/
  outs : Word
  /-- The first input record. -/
  inRow : Word
  /-- The first output record. -/
  outRow : Word
  /-- The number of inputs. -/
  numIn : Nat
  /-- The number of outputs. -/
  numOut : Nat

/-- The address of an input record. -/
def Copy.input (c : Copy) (j : Nat) : Word := rowAt c.inRow 96 j

/-- The address of an output record. -/
def Copy.output (c : Copy) (j : Nat) : Word := rowAt c.outRow 32 j

/-- The two arrays of records. -/
def Copy.rows (c : Copy) : List (Word × Nat) :=
  [(c.inRow, 96 * c.numIn), (c.outRow, 32 * c.numOut)]

/-- The frame with the argument slots, and the two arrays. -/
def Copy.writes (c : Copy) : List (Word × Nat) := (c.sp, 296) :: c.rows

end BtcLean.Impl.ISA.RV64.Legacy
