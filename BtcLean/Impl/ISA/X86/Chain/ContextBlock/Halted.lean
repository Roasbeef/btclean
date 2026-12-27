import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Stage

/-!
  # The type `Halted`

  This type belongs to `Frame.lean`:
  the frame of ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Later Since)
open Wide

/-- What holds when the function has its result `v` in front of the common end. -/
structure Halted (p : Permissions) (H : Heap (UserData p)) (fs : Word) (c : Nat) (v : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 808#64
  /-- The result. -/
  u0 : u 0 = v
  /-- The direction flag is clear. -/
  df : Forward u
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
