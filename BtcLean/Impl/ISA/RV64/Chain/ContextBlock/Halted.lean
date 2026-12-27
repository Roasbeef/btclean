import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Stage

/-!
  # The result of ContextualCheckBlock in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- What holds when the function has its result `v` in front of the common end. -/
structure Halted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : Nat) (v : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The address of the guard. -/
  u21 : u 21 = cell
  /-- The result. -/
  u20 : u 20 = v
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
