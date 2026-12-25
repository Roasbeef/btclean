import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.X86.HasherRoom

/-!
  # A call to one of Core's tagged hash functions on x86-64

  ComputeTapTweakHash, ComputeTapleafHash and ComputeTapbranchHash start
  from a global hash context that has absorbed the prefix of their tag. This
  condition lists what they share. The initializers of the global contexts
  are not covered.
-/

namespace BtcLean.Impl.ISA.X86.CoreTap

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core.Bip341 (tagPrefix)
open Core.Sha (Buffered)
open Hasher

/-- The size of the frame and of the saved registers. -/
abbrev frame (R : Routine) : Nat := R.size - 4104

/-- A call to the routine `R` for the tag `name`, whose global context is at
`tag`. The digest is stored at `dst`. The stack pointer is `sp` after the
prologue, and the return link is above the frame. -/
structure Request (R : Routine) (name : String) (tag : Word) (p : Permissions) (sp : Word)
    (s : State) (dst : Word) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = R.base
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + BitVec.ofNat 64 (frame R)
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The code is mapped. -/
  texts : Texts [(R.base, R.code)] p s.mem
  /-- The stack of the routine and its calls. -/
  room : StackRoom p 4104 (frame R) 8 sp
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + BitVec.ofNat 64 (frame R)) 8).toNat < 2 ^ 47
  /-- RDI is the result pointer. -/
  destArg : s.regs 7 = dst
  /-- The global context is a caller range. -/
  tagArea : Foreign R p sp tag 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered s.mem tag (tagPrefix name)
  /-- The stack guard is a caller range. -/
  guard : Foreign R p sp (s.fsBase + 40#64) 8
  /-- The result buffer is writable. -/
  write : UserSpan p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign R p sp dst 32
  /-- It overlaps neither the guard nor the return link. -/
  apart : DisjointRead dst 32 (s.fsBase + 40#64) 8 ∧
    DisjointRead dst 32 (sp + BitVec.ofNat 64 (frame R)) 8

end BtcLean.Impl.ISA.X86.CoreTap
