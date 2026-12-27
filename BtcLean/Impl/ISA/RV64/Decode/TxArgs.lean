import BtcLean.Impl.ISA.RV64.Decode.BufferRead
import BtcLean.Impl.ISA.RV64.Decode.ReaderTable

/-!
  # The arguments of btcd's transaction reader

  Checked claims: this module only has definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The ranges that the function writes itself. -/
def txRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 + 8#64, 64), (r 10, 64), (r 12, 40), (r 15, 8), (r 8, 72)]

/-- The arguments of the function. X10 has the transaction, X12 the reader, X15 a
scratch buffer of eight bytes and X8 the script buffer. -/
structure TxArgs (G : Program) (r : Nat → Word) : Prop where
  /-- The function may write the area of its caller. -/
  spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 64)
  /-- It may write the transaction. -/
  tx : Owned G.p.readable G.p.writable 8 (r 10, 64)
  /-- It may write the reader. -/
  self : Owned G.p.readable G.p.writable 8 (r 12, 40)
  /-- It may write the scratch buffer. -/
  buf : Owned G.p.readable G.p.writable 1 (r 15, 8)
  /-- The reader is a `*bytes.Buffer`. -/
  table : r 11 = bufferReaderTable
  /-- The transaction can have witnesses. -/
  enc : (r 14).setWidth 32 = 2#32
  /-- The length of the scratch buffer. -/
  len : r 16 = 8#64
  /-- Its capacity. -/
  cap : r 17 = 8#64

end BtcLean.Impl.ISA.RV64.Decode
