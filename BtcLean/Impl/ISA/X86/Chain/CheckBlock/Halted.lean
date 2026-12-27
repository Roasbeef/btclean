import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Stage

/-!
  # The type `Halted`

  This type belongs to `Frame.lean`:
  the frame of CheckBlock in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later Since)
open Wide

/-- What holds when the function has its result. R14 holds the result `v`. -/
structure Halted (p : Permissions) (H : Heap (UserData p)) (fs v : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 344#64
  /-- The result. -/
  u14 : u 14 = v
  /-- The direction flag is clear. -/
  df : Forward u
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
