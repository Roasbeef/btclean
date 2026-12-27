import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The type `RootCheckRegs`

  This type belongs to `RootFrame.lean`:
  the frame of CheckMerkleRoot in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open Wide

/-- The registers of the function after it has the root of the tree. -/
structure RootCheckRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 168#64
  /-- The state. -/
  u5 : u 5 = r 6
  /-- The result false. -/
  u12 : u 12 = 0#64
  /-- Registers that the function never touches. -/
  kept : Keeps [14, 15] u r
  /-- The direction flag is clear. -/
  df : Forward u

end BtcLean.Impl.ISA.X86.Chain
