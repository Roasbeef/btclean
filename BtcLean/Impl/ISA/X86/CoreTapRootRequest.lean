import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.X86.CoreTapBranchSites
import BtcLean.Impl.ISA.X86.CoreTapRootSites

/-!
  # Calls to x86-64 ComputeTaprootMerkleRoot

  The control block has 33 bytes and then 32 bytes for each level. Core
  checks this length before the call, and the function checks it again.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapRoot

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Bip341 (tagPrefix)
open Core.Sha (Buffered)
open Hasher (Texts user)
open StackBlock (Foreign)

/-- The stack block of the function and of all calls. -/
abbrev block : Word × Nat := (18446744073709547336#64, 4368)

/-- The linked code that a call needs. -/
abbrev codes : List (Word × Array (BitVec 8)) :=
  [(here, routine.code), (CoreTapBranch.here, CoreTapBranch.routine.code),
    (Compare.base, coreAMD64MemcmpPLT)]

/-- A call for a path with `k` levels. The root is stored at `dst`. The
return link is at `sp + 88`. -/
structure Request (p : Permissions) (sp : Word) (s : State) (dst control leaf : Word)
    (k : Nat) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + 88#64
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The code is mapped. -/
  texts : Texts codes p s.mem
  /-- The stack of the function and its calls. -/
  room : StackRoom p 4280 88 8 sp
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + 88#64) 8).toNat < 2 ^ 47
  /-- RDI is the result pointer. -/
  destArg : s.regs 7 = dst
  /-- RSI is the control block. -/
  controlArg : s.regs 6 = control
  /-- RDX is its length. -/
  lenArg : s.regs 2 = word (33 + 32 * k)
  /-- The path has at most 128 levels. -/
  small : k ≤ 128
  /-- RCX is the leaf hash. -/
  leafArg : s.regs 1 = leaf
  /-- The control block is a caller range. -/
  controlArea : Foreign (user p) block sp control (33 + 32 * k)
  /-- So is the leaf hash. -/
  leafArea : Foreign (user p) block sp leaf 32
  /-- The global context for the TapBranch tag is a caller range. -/
  tagArea : Foreign (user p) block sp CoreTapBranch.tagged 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered s.mem CoreTapBranch.tagged (tagPrefix "TapBranch")
  /-- The stack guard is a caller range. -/
  guard : Foreign (user p) block sp (s.fsBase + 40#64) 8
  /-- The result buffer is writable. -/
  write : UserSpan p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign (user p) block sp dst 32
  /-- It overlaps no other operand and not the return link. -/
  apart : DisjointRead dst 32 control (33 + 32 * k) ∧ DisjointRead dst 32 leaf 32 ∧
    DisjointRead dst 32 (s.fsBase + 40#64) 8 ∧ DisjointRead dst 32 CoreTapBranch.tagged 104 ∧
    DisjointRead dst 32 (sp + 88#64) 8

end BtcLean.Impl.ISA.X86.CoreTapRoot
