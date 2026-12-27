import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.FaultKnown

/-!
  # The end of a rejection in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The rejection is complete. It took `c` requests. -/
structure FaultDone (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The address of the guard. -/
  u21 : u 21 = cell
  /-- The result. -/
  u20 : u 20 = 0#64
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (lower r) c m heap
  /-- The state is rejected. -/
  rejected : RejectedState p H (r 11) 1#64 m heap

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
