import BtcLean.Impl.ISA.RV64.HasherEnv
import BtcLean.Impl.ISA.Core.Bip341.Message

/-!
  # Calls to Core's tagged hash functions on RV64

  ComputeTapTweakHash, ComputeTapleafHash and ComputeTapbranchHash copy a
  global SHA-256 context that has absorbed the prefix of a BIP340 tag. They
  store their digest in a buffer of the caller. This module states the
  premises that they share.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTap

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)
open Core.Bip341 (tagPrefix)
open Core.Sha (Buffered)
open Hasher

/-- A call to the routine `R` for the tag `name`, whose global context is at
`tag`. The digest is stored at `dst`. The stack pointer is `sp` after the
prologue. -/
structure Request (R : Routine) (name : String) (tag : Word) (p : Permissions) (sp cell : Word)
    (s : State) (dst : Word) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = R.base
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + BitVec.ofNat 64 (R.size - 4096)
  /-- The code is mapped and the stack block may be used. -/
  env : Env R p sp s.mem
  /-- RA is an even return address. -/
  link : s.regs 1 &&& ~~~1 = s.regs 1
  /-- A0 is the result pointer. -/
  destArg : s.regs 10 = dst
  /-- The global context is a caller range. -/
  tagArea : Foreign R p sp tag 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered s.mem tag (tagPrefix name)
  /-- The global offset table entry of the guard is a caller range. -/
  got : Foreign R p sp 0xd04a98 8
  /-- The entry holds the guard's address. -/
  gotEntry : readLE s.mem 0xd04a98 8 = cell
  /-- The stack guard is a caller range. -/
  guard : Foreign R p sp cell 8
  /-- It is aligned. -/
  round : cell.toNat % 8 = 0
  /-- The result buffer is writable. -/
  write : Span p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign R p sp dst 32
  /-- It does not overlap the guard. -/
  apart : DisjointRead dst 32 cell 8

end BtcLean.Impl.ISA.RV64.CoreTap
