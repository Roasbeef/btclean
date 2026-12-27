import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Size

/-!
  # The type `Walking`

  This type belongs to `Transactions.lean`:
  the loop over the transactions in CheckBlock of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The state in the loop. The next pointer is `a`. -/
structure Walking (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (a : Word) (u : Nat → Word) (heap : Memory) : Prop extends
    Stage p lib H cell c r m u heap, Wish r u where
  /-- The end of the pointers. -/
  u21 : u 21 = readLE m (r 10 + 88#64) 8
  /-- The state for the transaction. -/
  u22 : u 22 = r 2 - 192#64
  /-- The reason in this state. -/
  u24 : u 24 = r 2 - 184#64
  /-- The short text of the reason. -/
  u26 : u 26 = r 2 - 168#64
  /-- The short text of the message. -/
  u27 : u 27 = r 2 - 136#64
  /-- The message in this state. -/
  slot : readLE heap (r 2 - 360#64) 8 = r 2 - 152#64
  /-- The next pointer. -/
  next : readLE heap (r 2 - 368#64) 8 = a

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
