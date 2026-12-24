import BtcLean.Impl.ISA.RV64.LegacyCopySite

/-!
  # The permissions of a transaction copy in RV64 calcSignatureHash

  The edits write into the frame and into the two arrays of records. This
  module states that these ranges can be written and lie apart from everything
  else.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (signingWrite blankRow)
open BtcLean.Impl.ISA.RV64.Deletion (codeApart)
open BtcLean.Impl.ISA.Spend (rowAt RowEdit store_point)

/-- The permissions and distances of a working copy. -/
structure Place (p : Permissions) (c : Copy) : Prop where
  /-- The routine is executable. -/
  text : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size
  /-- The frame is aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The frame and the argument slots can be written. -/
  write : Span p.writable c.sp 296
  /-- They can be read. -/
  read : Span p.readable c.sp 296
  /-- The input table can be read. -/
  ins : Span p.readable c.ins (8 * c.numIn)
  /-- It is aligned. -/
  insAligned : c.ins.toNat % 8 = 0
  /-- The output table can be read. -/
  outs : Span p.readable c.outs (8 * c.numOut)
  /-- It is aligned. -/
  outsAligned : c.outs.toNat % 8 = 0
  /-- The input records can be written. -/
  inRow : Span p.writable c.inRow (96 * c.numIn)
  /-- They are aligned. -/
  inAligned : c.inRow.toNat % 8 = 0
  /-- The output records can be written. -/
  outRow : Span p.writable c.outRow (32 * c.numOut)
  /-- They are aligned. -/
  outAligned : c.outRow.toNat % 8 = 0
  /-- The write barrier flag can be read. -/
  barrier : DataAccess p.readable btcdRV64Barrier 4
  /-- The records do not overlap the frame. -/
  frame : Clear c.rows c.sp 296
  /-- No write reaches the input table. -/
  insAway : Clear c.writes c.ins (8 * c.numIn)
  /-- No write reaches the output table. -/
  outsAway : Clear c.writes c.outs (8 * c.numOut)
  /-- No write reaches the barrier flag. -/
  barrierAway : Clear c.writes btcdRV64Barrier 4
  /-- The two arrays do not overlap. -/
  apart : DisjointRead c.inRow (96 * c.numIn) c.outRow (32 * c.numOut)

end BtcLean.Impl.ISA.RV64.Legacy
