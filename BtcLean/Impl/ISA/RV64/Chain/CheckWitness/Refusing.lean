import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Frame
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.RejectCover

/-!
  # The type `Refusing`

  This type belongs to `Reject.lean`:
  the rejections of CheckWitnessMalleation of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- What a rejection starts with. -/
structure Refusing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r u : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Linked p CoreBlockRV64.image m
  /-- The functions of the library. -/
  cover : RejectCover p lib H
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 16688#64, 16688)
  /-- It is in use. -/
  stackTaken : H.Owned m (r 2 - 16688#64) 16688
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 16688#64, 16688) (r 12, 72)
  /-- The state. -/
  fresh : FreshState p H (r 12) m
  /-- The texts. -/
  texts : Constant p coreRV64CommitmentTextsBase coreRV64CommitmentTexts m
  /-- There is room for seven requests. -/
  room : ∃ k, H.room m (k + 7)
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 304#64
  /-- The state. -/
  u8 : u 8 = r 12
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
