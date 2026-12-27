import BtcLean.Impl.ISA.X86.Chain.SigOps

/-!
  # The type `Counting`

  This type belongs to `LegacySigOps.lean`:
  the legacy signature-operation count of a transaction in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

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
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 56#64
  /-- The count so far. -/
  u5 : u 5 = zx (word acc)
  /-- The registers that the function does not use. -/
  kept : Keeps [14, 15] u r
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The saved register R13. -/
  s13 : readLE heap (r 4 - 8#64) 8 = r 13
  /-- The saved register R12. -/
  s12 : readLE heap (r 4 - 16#64) 8 = r 12
  /-- The saved register RBP. -/
  s5 : readLE heap (r 4 - 24#64) 8 = r 5
  /-- The saved register RBX. -/
  s3 : readLE heap (r 4 - 32#64) 8 = r 3
  /-- The guard value of the stack. -/
  sg : readLE heap (r 4 - 48#64) 8 = readLE m (fs + 40#64) 8
  /-- Only the stack has changed. -/
  changes : Changes [(r 4 - 232#64, 232)] m heap

end BtcLean.Impl.ISA.X86.Chain
