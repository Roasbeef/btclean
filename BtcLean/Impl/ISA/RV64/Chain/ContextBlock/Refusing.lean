import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.RejectCover
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Fault
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Frame

/-!
  # The start of a rejection in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- What a rejection starts with. -/
structure Refusing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (f : Fault) (r u : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Linked p CoreBlockRV64.image m
  /-- The functions of the library. -/
  cover : CheckWitness.RejectCover p lib H
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488)
  /-- It is in use. -/
  stackTaken : H.Owned m (r 2 - 17488#64) 17488
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72)
  /-- The state. -/
  fresh : FreshState p H (r 11) m
  /-- The reason for the rejection of a lock time. -/
  finality : Constant p coreRV64FinalityTextsBase coreRV64FinalityTexts m
  /-- The other texts. -/
  texts : Constant p coreRV64ContextTextsBase coreRV64ContextTexts m
  /-- There is room for four requests. -/
  room : ∃ k, H.room m (k + 4)
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 800#64
  /-- The state. -/
  u9 : u 9 = r 11
  /-- The address of the guard. -/
  u21 : u 21 = cell
  /-- The copy of the script for the height has no block. -/
  short : f = .height → u 22 ≤ 28#64
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
