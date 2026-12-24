import BtcLean.Impl.ISA.RV64.DeletionFrame

/-!
  # The output buffer of the RV64 removal loop

  The buffer is as large as the script and lies apart from everything that the
  caller provides.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

/-- A caller's frame together with a separate buffer as large as the script. -/
structure Fits (p : Permissions) (c : Site) (size width : Nat) : Prop
    extends Frame p c.toCall size width where
  /-- The buffer can be written. -/
  output : Span p.writable c.dst size
  /-- The buffer lies outside the frame area. -/
  buffer : DisjointRead c.dst size (c.sp - 8) 176
  /-- The buffer lies outside the script. -/
  scriptApart : DisjointRead c.dst size c.src size
  /-- The buffer lies outside the pattern. -/
  patternApart : DisjointRead c.dst size c.ptr width
  /-- The buffer lies outside the stack bound. -/
  guardApart : DisjointRead c.dst size (c.thread + 16) 8
  /-- The buffer does not contain the vector flag. -/
  flagApart : DisjointRead c.dst size vectorFlag 1

end BtcLean.Impl.ISA.RV64.Deletion
