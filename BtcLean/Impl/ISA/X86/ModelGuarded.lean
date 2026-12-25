import BtcLean.Impl.ISA.X86.LoopModelPrices
import BtcLean.Impl.ISA.X86.ModelLoop

/-!
  # The guarded heap of the example on x86-64

  The heap of the example has room only while the assertion cache is valid. The
  cache of the example memory is valid, so nothing changes for this memory.

  Checked claims:
  * The facts about the arena hold for the guarded heap.
  * The example memory has the same room in both views.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Serialize

variable {body : TxBody} {i depth : Nat} {input : TxIn} {sig pk : List UInt8}
  {flags : Script.Flags} {mark : Bool} {m : Memory}

/-- The facts about the arena hold for the guarded heap. -/
theorem carried : Carried heap depth m where
  frame f := GoFrame.guarded f
  owned _ _ o := GoOwned.guarded o

/-- The room at the entry of Execute. -/
theorem heap_room :
    heap.room (board mark body i input sig pk flags) = 8 * (2 ^ 42 - 6070) := by
  unfold heap
  rw [GoHeap.guarded_room board_cached]
  change 8 * (2 ^ 42 - arena.used _) = _
  rw [board_used]

end BtcLean.Impl.ISA.X86.Model
