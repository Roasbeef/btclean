import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Stage

/-!
  # The type `Halted`

  This type belongs to `Frame.lean`:
  the frame of CheckWitnessMalleation of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later Since)
open Wide

/-- What holds when the function has its result `v`. -/
structure Halted (p : Permissions) (H : Heap (UserData p)) (fs v : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 328#64
  /-- The result. -/
  u0 : u 0 = v
  /-- The direction flag is clear. -/
  df : Forward u
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
