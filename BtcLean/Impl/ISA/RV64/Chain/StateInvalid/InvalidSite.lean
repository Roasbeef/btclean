import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.FreshState
import BtcLean.Impl.ISA.RV64.Chain.StringAssign

/-!
  # The type `InvalidSite`

  This type belongs to `StateInvalid.lean`:
  recording a rejection in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- What the caller provides. A0 is the state, A1 the result code, A2 the
reason and A3 the message. -/
structure InvalidSite (p : Permissions) (H : Heap (Data p)) (n k : Nat) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4272#64) 4272
  /-- The state. -/
  state : FreshState p H (r 10) m
  /-- The state is not on the stack. -/
  gap : Apart (r 2 - 4272#64, 4272) (r 10, 72)
  /-- The reason. -/
  reason : Source p H (r 10 + 8#64) (r 12) (r 2 - 4272#64, 4272) n m
  /-- The message. -/
  message : Source p H (r 10 + 40#64) (r 13) (r 2 - 4272#64, 4272) k m
  /-- The reason is not inside the state. -/
  reasonGap : Apart (r 10, 72) (r 12, 32)
  /-- The message is not inside the state. -/
  messageGap : Apart (r 10, 72) (r 13, 32)
  /-- There is room for two blocks. -/
  room : ∃ j, H.room m (j + 2)

end BtcLean.Impl.ISA.RV64.Chain
