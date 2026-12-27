import BtcLean.Impl.ISA.X86.LoopModelPrices
import BtcLean.Impl.ISA.X86.ModelLoop

/-!
  # The guarded heap of the example on x86-64

  The heap of the example has room only while the assertion cache is valid. The
  cache of the example memory is valid, so nothing changes for this memory.

  Checked claims:
  * The facts about the arena hold for the guarded heap.
  * The example memory has the same room in both views, for every engine in it.
  * An allocation takes at most seven more bytes than its size.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Serialize

variable {body : TxBody} {i depth : Nat} {input : TxIn} {sig pk : List UInt8}
  {flags : Script.Flags} {mark : Bool} {m : Memory}

/-- The facts about the arena hold for the guarded heap. -/
theorem carried : Carried heap depth m where
  frame f := GoFrame.guarded f
  owned _ _ o := GoOwned.guarded o

/-- An allocation takes at most seven more bytes than its size. -/
theorem heap_charge (n : Nat) : heap.charge n ≤ n + 7 := by
  change 8 * ((n + 7) / 8) ≤ _
  omega

/-- The room at the entry of Execute, for every engine. -/
theorem ground_room {E : Nat → Word} {low : Memory} :
    heap.room (ground E low) = 8 * (0xf1fff800000 - 6070) := by
  refine (GoHeap.guarded_room ground_cached).trans ?_
  change 8 * (0xf1fff800000 - arena.used _) = _
  rw [ground_used]

/-- The room at the entry of Execute. -/
theorem heap_room :
    heap.room (board mark body i input sig pk flags) = 8 * (0xf1fff800000 - 6070) := ground_room

end BtcLean.Impl.ISA.X86.Model
