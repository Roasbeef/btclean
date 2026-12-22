import BtcLean.Impl.ISA.RV64.ExecuteZeroPush
import BtcLean.Impl.ISA.StackPush

/-!
  # The common empty-slice update for an initial OP_0

  Both dispatchers use the same nil header in slot zero. This relates
  the empty-item stores to the stack model for arbitrary slices.

  Checked claims:
  * The two descriptions write exactly the same memory.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV (Memory Word)
open Tokenizer (word)

/-- The initial OP_0 update writes the ordinary first stack slot
with zero pointer, length and capacity. -/
theorem pushedZero_eq_write (m : Memory) (vm main : Word) :
    pushedZero m vm main = StackPush.write m vm main 0 0 0 0 := by
  have slot : StackPush.slot main 0 = main := by simp [StackPush.slot, word]
  simp [pushedZero, NewEngine.stackStores, StackPush.write, slot, word]

end BtcLean.Impl.ISA.RV64.Execute
