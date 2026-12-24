import BtcLean.Impl.ISA.RV64.DeletionPlace

/-!
  # The permissions of one RV64 findAndDelete call

  The caller provides these permissions and distances for a script and a
  pattern of the given lengths.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)

/-- The permissions and distances that the caller provides for a script and a
pattern of the given lengths. -/
structure Frame (p : Permissions) (c : Call) (size width : Nat) : Prop where
  /-- The frame is eight-byte aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The return link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The frame, the link slot below it and the argument slots above it can be
  written. -/
  write : Span p.writable (c.sp - 8) 176
  /-- They can also be read. -/
  read : Span p.readable (c.sp - 8) 176
  /-- The script can be read. -/
  script : Span p.readable c.src size
  /-- The pattern can be read. -/
  pattern : Span p.readable c.ptr width
  /-- The stack bound can be read. -/
  guard : DataAccess p.readable (c.thread + 16) 8
  /-- The vector flag can be read. -/
  flag : p.readable vectorFlag
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : size ≤ c.cap ∧ c.cap < 2 ^ 63
  /-- Both lengths are in the range of the byte routines. -/
  small : size < 2 ^ 31 ∧ width < 2 ^ 31
  /-- The pattern is not empty. -/
  positive : 0 < width
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size
  /-- The script lies outside the frame area. -/
  scriptAway : DisjointRead (c.sp - 8) 176 c.src size
  /-- The pattern lies outside the frame area. -/
  patternAway : DisjointRead (c.sp - 8) 176 c.ptr width
  /-- The stack bound lies outside the frame area. -/
  guardAway : DisjointRead (c.sp - 8) 176 (c.thread + 16) 8
  /-- The vector flag lies outside the frame area. -/
  flagAway : DisjointRead (c.sp - 8) 176 vectorFlag 1

end BtcLean.Impl.ISA.RV64.Deletion
