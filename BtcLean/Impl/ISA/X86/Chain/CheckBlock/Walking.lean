import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Stage
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Wish

/-!
  # The type `Walking`

  This type belongs to `Transactions.lean`:
  the loop over the transactions in CheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide

/-- The state in the loop. The next pointer is `a`. -/
structure Walking (p : Permissions) (H : Heap (UserData p)) (fs : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (a : Word) (u : Nat → Word) (heap : Memory) : Prop extends
    Stage p H fs c r m u heap, Wish r u where
  /-- The block. -/
  u3 : u 3 = r 7
  /-- The end of the pointers. -/
  u15 : u 15 = readLE m (r 7 + 88#64) 8
  /-- The message in the state for the transaction. -/
  u14 : u 14 = r 4 - 96#64
  /-- The state for the transaction. -/
  state : readLE heap (r 4 - 344#64) 8 = r 4 - 136#64
  /-- The short text of the reason. -/
  reason : readLE heap (r 4 - 336#64) 8 = r 4 - 112#64
  /-- The short text of the message. -/
  message : readLE heap (r 4 - 320#64) 8 = r 4 - 80#64
  /-- The next pointer. -/
  next : readLE heap (r 4 - 312#64) 8 = a

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
