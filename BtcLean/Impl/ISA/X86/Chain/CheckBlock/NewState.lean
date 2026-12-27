import BtcLean.Impl.ISA.RV64.Chain.StateInvalid.FreshState
import BtcLean.Impl.ISA.RV64.Chain.StringAt
import BtcLean.Impl.ISA.X86.Chain.Ruled

/-!
  # The type `NewState`

  This type belongs to `Transactions.lean`:
  the loop over the transactions in CheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState StringAt)
open Wide

/-- The new state for a transaction. -/
structure NewState (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (heap : Memory) :
    Prop where
  /-- It has no verdict. -/
  fresh : FreshState (user p) H (r 4 - 136#64) heap
  /-- The reason is empty. -/
  reason : StringAt (user p) H (r 4 - 128#64) 0 [] heap
  /-- The message is empty. -/
  message : StringAt (user p) H (r 4 - 96#64) 0 [] heap

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
