import BtcLean.Impl.ISA.RV64.GrowRows
import BtcLean.Impl.ISA.RV64.SetStackLongTable

/-!
  # What btcd needs for a witness with more than 1,000 items on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.RV64.Method (RowPrice)

/-- The runtime can move the table of the main stack. It may use `d` bytes of the stack, and
`rate` bytes of the heap pay for each item. Execute has `need` bytes of stack for its calls. The
witness has `size` items. btcd reads at most 4,000,000 items from the network. -/
structure LongSupplies (p : Permissions) (lib : Library) (H : GoHeap) (need d rate size : Nat) :
    Prop where
  /-- The append of a row to a full table. -/
  grows : GrowsRows p lib H d
  /-- The price of a longer table. -/
  price : RowPrice H rate
  /-- The stack. -/
  deep : 496 + d ≤ need
  /-- The number of items. -/
  few : size < 2 ^ 28

end BtcLean.Impl.ISA.RV64.Loop
