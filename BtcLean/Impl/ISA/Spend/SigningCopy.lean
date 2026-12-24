import BtcLean.Impl.ISA.Spend.RowPass

/-!
  # The addresses of a transaction copy in calcSignatureHash

  The routine edits a private copy of the transaction. The copy consists of a
  header in the frame, two tables of pointers and two arrays of records. Both
  64-bit targets use the same layout.
-/

namespace BtcLean.Impl.ISA.Spend.Signing

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The addresses and sizes of one working copy. -/
structure Copy where
  /-- The base of the frame. -/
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

end BtcLean.Impl.ISA.Spend.Signing
