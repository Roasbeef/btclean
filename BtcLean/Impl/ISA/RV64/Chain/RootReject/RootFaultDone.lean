import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.RootKnown
import BtcLean.Impl.ISA.RV64.Chain.RootReject.RootFaultKnown
import BtcLean.Impl.ISA.RV64.Chain.RootReject.RootFaultRegs

/-!
  # The type `RootFaultDone`

  This type belongs to `RootReject.lean`:
  the rejections of `CheckMerkleRoot` in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The rejection is complete. -/
structure RootFaultDone (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The registers. -/
  regs : RootFaultRegs cell r u
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (rootDesk r) 4 m heap
  /-- The state is rejected. -/
  rejected : RejectedState p H (r 11) 5#64 m heap

end BtcLean.Impl.ISA.RV64.Chain
