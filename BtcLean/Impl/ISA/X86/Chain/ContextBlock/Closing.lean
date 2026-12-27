import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Stage

/-!
  # The type `Closing`

  This type belongs to `Weight.lean`:
  the weight of the block in ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Later Since)
open Wide

/-- What holds after the witness check. -/
structure Closing (p : Permissions) (H : Heap (UserData p)) (fs : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 808#64
  /-- The state. -/
  u5 : u 5 = r 6
  /-- The direction flag is clear. -/
  df : Forward u
  /-- Read-only bytes are the same. -/
  later : Later (user p) m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState (user p) H (r 6) heap

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
