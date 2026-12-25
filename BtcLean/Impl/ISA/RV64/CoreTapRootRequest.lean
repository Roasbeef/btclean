import BtcLean.Impl.ISA.RV64.CoreTapBranchMain
import BtcLean.Impl.ISA.RV64.CoreTapRootFrame
import BtcLean.Impl.ISA.RV64.HasherRoom

/-!
  # Calls to RV64 ComputeTaprootMerkleRoot

  The control block has 33 bytes and one 32-byte hash for each level of the
  path. The stack block includes the frame of ComputeTapbranchHash and the
  stack that its calls use.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapRoot

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Bip341 (tagPrefix)
open Core.Sha (Buffered)
open Hasher (Room Texts)
open StackBlock (Foreign)

/-- The stack block of the function and of all calls. -/
abbrev block : Word × Nat := (18446744073709547312#64, 4448)

/-- The linked code that a call needs. -/
abbrev codes : List (Word × Array (BitVec 8)) :=
  [(here, routine.code), (CoreTapBranch.here, CoreTapBranch.routine.code),
    (Compare.base, coreRV64MemcmpPLT)]

/-- A call for a path with `k` levels. The root is stored at `dst`. The
stack pointer at entry is `sp + 144`. -/
structure Request (p : Permissions) (sp cell : Word) (s : State) (dst control leaf : Word)
    (k : Nat) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + 144#64
  /-- The code is mapped. -/
  texts : Texts codes p s.mem
  /-- The stack block may be used. -/
  room : Room p block sp
  /-- RA is an even return address. -/
  link : s.regs 1 &&& ~~~1 = s.regs 1
  /-- A0 is the result pointer. -/
  destArg : s.regs 10 = dst
  /-- A1 is the control block. -/
  controlArg : s.regs 11 = control
  /-- A2 is its length. -/
  lenArg : s.regs 12 = word (33 + 32 * k)
  /-- The path has at most 128 levels. -/
  small : k ≤ 128
  /-- A3 is the leaf hash. -/
  leafArg : s.regs 13 = leaf
  /-- The control block is a caller range. -/
  controlArea : Foreign p.readable block sp control (33 + 32 * k)
  /-- So is the leaf hash. -/
  leafArea : Foreign p.readable block sp leaf 32
  /-- The global context for the TapBranch tag is a caller range. -/
  tagArea : Foreign p.readable block sp CoreTapBranch.tagged 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered s.mem CoreTapBranch.tagged (tagPrefix "TapBranch")
  /-- The global offset table entry of the guard is a caller range. -/
  got : Foreign p.readable block sp 0xd04a98 8
  /-- The entry holds the guard's address. -/
  gotEntry : readLE s.mem 0xd04a98 8 = cell
  /-- The stack guard is a caller range. -/
  guard : Foreign p.readable block sp cell 8
  /-- It is aligned. -/
  round : cell.toNat % 8 = 0
  /-- The result buffer is writable. -/
  write : Span p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign p.readable block sp dst 32
  /-- It overlaps no other operand. -/
  apart : DisjointRead dst 32 control (33 + 32 * k) ∧ DisjointRead dst 32 leaf 32 ∧
    DisjointRead dst 32 cell 8 ∧ DisjointRead dst 32 CoreTapBranch.tagged 104 ∧
    DisjointRead dst 32 0xd04a98 8

end BtcLean.Impl.ISA.RV64.CoreTapRoot
