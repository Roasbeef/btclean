import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# The local values of the loop of `UpdateCoins` on x86-64

The loop keeps the pointer to the current input and the pointer to the undo data in
registers. The other values that it needs are on the stack.

Checked claims:

* `UpdateLocals.copied`: the values survive a step that keeps their bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {r : Nat → Word} {e : Word} {m heap : Memory}

/-- The local values of the loop. The inputs end at `e`. -/
structure UpdateLocals (e : Word) (r : Nat → Word) (heap : Memory) : Prop where
  /-- The view. -/
  view : readLE heap (r 4 - 120#64) 8 = r 6
  /-- The end of the inputs. -/
  last : readLE heap (r 4 - 112#64) 8 = e
  /-- The transaction. -/
  tx : readLE heap (r 4 - 88#64) 8 = r 7
  /-- The height. -/
  height : readLE heap (r 4 - 76#64) 4 = ((r 1).setWidth 32).setWidth 64

/-- The values survive a step that keeps their bytes. -/
theorem UpdateLocals.copied (h : UpdateLocals e r m)
    (frame : Copy m heap (r 4 - 120#64) (r 4 - 120#64) 48) :
    UpdateLocals e r heap := by
  obtain ⟨view, last, tx, height⟩ := h
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
