import BtcLean.Impl.ISA.RV64.VerifyStackView
import BtcLean.Impl.ISA.RV64.EvalInitialPushed

/-!
  # The two-slot RV64 stack with an empty signature

  The outer array is allocated even when its first payload is null.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {sp array : Word} {capacity : Nat}
variable {m : Memory} {items : Items}

/-- The stack header in VerifyScript, its whole allocation and the
occupied prefix in push order, all in one memory. -/
structure ItemStack (p : Permissions) (live : Word → Prop) (m : Memory)
    (sp array : Word) (capacity : Nat) (items : Items) : Prop where
  /-- The main stack has an item to test. -/
  nonempty : items ≠ []
  /-- Every occupied header fits inside the array. -/
  fits : items.length ≤ capacity
  /-- The caller's header distinguishes the end from the capacity. -/
  header : Output.Header m (sp + 56) array (stackEnd array items)
    (array + word (24 * capacity))
  /-- The header array is separate from caller data and every payload. -/
  slots : Heap.Fresh (withItems live items) p.readable p.writable 0 0 array (24 * capacity)
  /-- Each nonempty item owns a separate buffer. -/
  owned : Backed live p.readable p.writable items
  /-- The occupied headers address precisely those buffers. -/
  entries : Contents m array items

end BtcLean.Impl.ISA.RV64.Verify
