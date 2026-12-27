import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Regs
import BtcLean.Impl.ISA.X86.Chain.StateInvalid

/-!
  # The type `Refused`

  This type belongs to `Reject.lean`:
  the rejections of CheckBlock in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later RejectedState Since)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The rejection is complete. The strings have cost `c` requests. -/
structure Refused (p : Permissions) (H : Heap (UserData p)) (c : Nat) (S : List (Word × Nat))
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 344#64
  /-- The result false. -/
  u14 : u 14 = 0#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image heap
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] S c m heap
  /-- The state is rejected. -/
  rejected : RejectedState (user p) H (r 6) 1#64 m heap

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
