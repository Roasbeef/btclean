import BtcLean.Impl.ISA.X86.GrowRows
import BtcLean.Impl.ISA.X86.PayToHashSetTable

/-!
  # The table for a long witness of a tapscript on x86-64

  Checked claims:
  * This module contains only a definition.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.PayToHash (RowPrice)

/-- What the runtime provides for a tapscript and `count - 1` items that do not fit in the table of
the main stack. Its calls get `depth` bytes of the stack, and `copy` bounds the heap for the items.
btcd rejects such a spend before the first opcode. -/
structure LongSupplies (p : Permissions) (lib : Library) (H : GoHeap) (depth count copy : Nat) :
    Prop where
  /-- The runtime can move the table of the stack. -/
  grows : GrowsRows p lib H depth
  /-- The heap for the longer table and for the copy of the stack. -/
  price : ∃ rate, RowPrice H rate ∧ 3 * (count - 1) * rate + H.charge (24 * (count - 1)) ≤ copy

end BtcLean.Impl.ISA.X86.NewEngine
