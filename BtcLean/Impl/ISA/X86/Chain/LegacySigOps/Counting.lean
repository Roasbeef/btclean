import BtcLean.Impl.ISA.RV64.Chain.LegacySigOps
import BtcLean.Impl.ISA.X86.Chain.SigOps

/-!
  # The frame of the legacy signature-operation count on x86-64

  Checked claims:
  * This module states the frame of the function between two scripts. The proof
    of the function uses it.
-/

namespace BtcLean.Impl.ISA.X86.Chain.LegacySigOps

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (zx)
open Wide

/-- The frame of the function while it counts. The registers `u` and the
memory `heap` are the current ones, and `r` and `m` those of the entry. -/
structure Counting (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (acc : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The code of Core is linked. -/
  code : Linked p CoreBlockAMD64.image heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 56#64
  /-- The low half of the count so far. -/
  u5 : u 5 = zx (word acc)
  /-- These registers still have their values from the entry. -/
  kept : Keeps [14, 15] u r
  /-- String instructions go forward. -/
  df : Forward u
  /-- The saved R13. -/
  s13 : readLE heap (r 4 - 8#64) 8 = r 13
  /-- The saved R12. -/
  s12 : readLE heap (r 4 - 16#64) 8 = r 12
  /-- The saved RBP. -/
  s5 : readLE heap (r 4 - 24#64) 8 = r 5
  /-- The saved RBX. -/
  s3 : readLE heap (r 4 - 32#64) 8 = r 3
  /-- The stack guard. -/
  sg : readLE heap (r 4 - 48#64) 8 = readLE m (fs + 40#64) 8
  /-- Only the frame has changed. -/
  changes : Changes [(r 4 - 232#64, 232)] m heap

end BtcLean.Impl.ISA.X86.Chain.LegacySigOps
