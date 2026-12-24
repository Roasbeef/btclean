import BtcLean.Impl.ISA.Spend.SigningCopy

/-!
  # The room of a transaction copy in calcSignatureHash

  The two arrays of records do not wrap, and they do not overlap.
-/

namespace BtcLean.Impl.ISA.Spend.Signing

open BtcLean.Impl.Btcd.RiscV (DisjointRead)

/-- The arrays of records of a working copy. -/
structure Room (c : Copy) : Prop where
  /-- The input records do not wrap. -/
  fitsIn : 96 * c.numIn ≤ 2 ^ 64
  /-- The output records do not wrap. -/
  fitsOut : 32 * c.numOut ≤ 2 ^ 64
  /-- The two arrays do not overlap. -/
  apart : DisjointRead c.inRow (96 * c.numIn) c.outRow (32 * c.numOut)

end BtcLean.Impl.ISA.Spend.Signing
