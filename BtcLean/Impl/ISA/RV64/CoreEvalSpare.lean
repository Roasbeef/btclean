import BtcLean.Impl.ISA.RV64.CoreEvalItem
import BtcLean.Impl.ISA.RV64.CoreEvalTemp

/-!
  # Vectors in the frame of a stack opcode on RV64

  The handlers of the opcodes that copy elements build each copy in a
  vector in the frame before they push it. Every handler has its own slots.

  Checked claims:
  * These slots miss each other and all slots that hold the state between
    two steps.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

/-- A vector in the frame. Its block has the size of its contents. -/
structure Spare where
  /-- The offset of its header from the stack pointer. -/
  slot : Word
  /-- The start of the block, or null. -/
  ptr : Word
  /-- The contents. -/
  bytes : List UInt8

/-- The block of the vector. -/
def Spare.blocks (v : Spare) : List (Word × Nat) := scriptBlocks v.ptr v.bytes.length

/-- The header of the vector, as a slot of the frame. -/
def Spare.header (v : Spare) : Word × Nat := (v.slot, 24)

/-- The headers of the vectors of all handlers. -/
def spareSlots : List (Word × Nat) :=
  [(384#64, 24), (408#64, 24), (432#64, 24), (456#64, 24), (480#64, 24), (504#64, 24),
    (528#64, 24), (552#64, 24), (576#64, 24), (600#64, 24), (672#64, 24), (696#64, 24),
    (720#64, 24), (872#64, 24)]

/-- The vectors are in the frame. -/
theorem spare_fit : ∀ o ∈ spareSlots, (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by decide

/-- The same for the offset of a header. -/
theorem spare_slot {o : Word} (mem : (o, 24) ∈ spareSlots) :
    (o + 65776#64).toNat + 24 ≤ 67520 := by
  simpa only using spare_fit _ mem

/-- The header of a vector is in the frame. -/
theorem Spare.fit {v : Spare} (mem : v.header ∈ spareSlots) :
    (v.slot + 65776#64).toNat + 24 ≤ 67520 := spare_slot mem

/-- They do not overlap. -/
theorem spare_apart : ∀ o ∈ spareSlots, ∀ z ∈ spareSlots, o ≠ z →
    SlotsApart o z := by decide

/-- They miss the state. -/
theorem spare_state : ∀ o ∈ spareSlots, ∀ z ∈ stageSlots, SlotsApart o z := by decide

/-- The end of the contents in a header misses the other headers. -/
theorem spare_end : ∀ o ∈ spareSlots, ∀ z ∈ spareSlots, o ≠ z →
    SlotsApart (o.1 + 8#64, 8) z := by decide

/-- It misses the state and is in the frame. The other two pointers of its own
header are apart from it. -/
theorem spare_end_state : ∀ o ∈ spareSlots, (∀ z ∈ stageSlots, SlotsApart (o.1 + 8#64, 8) z) ∧
    (o.1 + 8#64 + 65776#64).toNat + 8 ≤ 67520 ∧ SlotsApart (o.1 + 8#64, 8) (o.1, 8) ∧
    SlotsApart (o.1 + 8#64, 8) (o.1 + 16#64, 8) := by decide

/-- Their headers are aligned. -/
theorem spare_even : ∀ o ∈ spareSlots, o.1.toNat % 8 = 0 := by decide

/-- The call that grows the stack does not change them. -/
theorem spare_grow : ∀ o ∈ spareSlots, ∀ z ∈ growSlots, SlotsApart z o := by decide

/-- The slots that a call or a handler changes for a moment. -/
def callSlots : List (Word × Nat) := [(18446744073709547520#64, 4096), (120#64, 16)]

/-- They are in the frame. -/
theorem call_fit : ∀ o ∈ callSlots, (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by decide

/-- They miss the state. -/
theorem call_state : ∀ o ∈ callSlots, ∀ z ∈ stageSlots, SlotsApart o z := by decide

/-- They miss the vectors. -/
theorem call_spare : ∀ o ∈ callSlots, ∀ z ∈ spareSlots, SlotsApart o z := by decide

/-- The opcode of the handler is in the frame apart from the vectors. -/
theorem spare_cell : ∀ o ∈ spareSlots, SlotsApart o (204#64, 4) := by decide

/-- Calls do not change it. -/
theorem call_cell : ∀ o ∈ callSlots, SlotsApart o (204#64, 4) := by decide

end BtcLean.Impl.ISA.RV64.CoreEval
