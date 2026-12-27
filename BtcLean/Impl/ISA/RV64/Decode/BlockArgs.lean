import BtcLean.Impl.ISA.RV64.Decode.ReaderLibrary
import BtcLean.Impl.ISA.RV64.Decode.ReaderTable
import BtcLean.Impl.ISA.RV64.Decode.TxFrame

/-!
  # The arguments of btcd's block reader

  The function is `MsgBlock.BtcDecode`. X10 points to the block, X11 and X12 are the reader, and
  X14 is the kind of transactions.

  Checked claims: none. The module has definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The ranges that the function may write: the area of its caller, the block and the reader. -/
abbrev blockRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 + 8#64, 32), (r 10, 128), (r 12, 40)]

/-- The depth of the calls of the function. -/
abbrev blockDepth (G : Program) : Nat := txDepth G + 480

/-- The frame of the function. -/
abbrev blockFrame (r : Nat → Word) : Word × Nat := (r 2 + 18446744073709551320#64, 296)

/-- What the function gets. -/
structure BlockArgs (G : Program) (r : Nat → Word) : Prop where
  /-- The function may write the area of its caller. -/
  spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32)
  /-- It may write the block. -/
  msg : Owned G.p.readable G.p.writable 8 (r 10, 128)
  /-- It may write the reader. -/
  self : Owned G.p.readable G.p.writable 8 (r 12, 40)
  /-- The reader is a `*bytes.Buffer`. -/
  table : r 11 = bufferReaderTable
  /-- The transactions can have witnesses. -/
  enc : (r 14).setWidth 32 = 2#32

end BtcLean.Impl.ISA.RV64.Decode
