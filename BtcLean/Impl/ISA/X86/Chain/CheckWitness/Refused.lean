import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Refusing

/-!
  # The type `Refused`

  This type belongs to `Dropped.lean`:
  the rejections of CheckWitnessMalleation of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later RejectedState Since)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The rejection is complete. -/
structure Refused (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 328#64
  /-- The result false. -/
  u0 : u 0 = 0#64
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The code. -/
  code : Linked p CoreBlockAMD64.image heap
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (lower r) 7 m heap
  /-- The state is rejected. -/
  rejected : RejectedState (user p) H (r 2) 5#64 m heap

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
