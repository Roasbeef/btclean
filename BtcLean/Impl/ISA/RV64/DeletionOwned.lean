import BtcLean.Impl.ISA.RV64.DeletionResult
import BtcLean.Impl.ISA.RV64.GoSlice
import BtcLean.Impl.ISA.RV64.ExecuteFindReserve

/-!
  # The runtime's knowledge at the entry of RV64 findAndDelete

  The runtime counts every byte that the call reads as in use. An allocation
  therefore leaves these bytes alone.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Script (findAndDelete)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag findReserve findSaved findSaved_frame)

set_option maxRecDepth 32768

/-- The code around the allocation. -/
def allocTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice)]

/-- What the runtime knows about the caller's bytes at the entry. An
allocation leaves everything alone that the call reads. -/
structure Owned (H : GoHeap) (m : Memory) (c : Call) (size width : Nat) : Prop where
  /-- The link slot and the frame area are in use. -/
  area : Span (H.live m) (c.sp - 8) 176
  /-- The runtime's records lie outside them. -/
  records : ∀ x, H.records x → 176 ≤ (x - (c.sp - 8)).toNat
  /-- The frame and the argument slots are safe. -/
  slots : Span (H.Safe c.sp m) c.sp 168
  /-- The script is safe. -/
  script : Span (H.Safe c.sp m) c.src size
  /-- The pattern is safe. -/
  pattern : Span (H.Safe c.sp m) c.ptr width
  /-- The stack bound is safe. -/
  guard : Span (H.Safe c.sp m) (c.thread + 16) 8
  /-- The vector flag is safe. -/
  flag : H.Safe c.sp m vectorFlag
  /-- The code is safe. -/
  code : ∀ t ∈ texts, Span (H.Safe c.sp m) t.1 t.2.size
  /-- There is room for a buffer as large as the script. -/
  room : H.charge size ≤ H.room m

end BtcLean.Impl.ISA.RV64.Deletion
