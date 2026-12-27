import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Saved
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Stage

/-!
  # The last stage of ContextualCheckBlock in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- What holds after the witness check. Register 20 has the result true. -/
structure Closing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The result. -/
  u20 : u 20 = 1#64
  /-- The address of the guard. -/
  u21 : u 21 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap
  /-- The state has no verdict yet. -/
  fresh : FreshState p H (r 11) heap

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
