import BtcLean.Impl.ISA.Core.StackRowsMiddle
import BtcLean.Impl.ISA.RV64.CoreEvalGrowCall

/-!
  # A stack that is full and a vector to be inserted on RV64

  This is what an insertion needs from its caller. The function at `sp` can
  be a separate one or the push of a vector.

  Checked claims:
  * The stack and the vector are unchanged while only the frame and new
    blocks change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

/-- The memory at the start of an insertion at place `i`. -/
structure Insertion (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (sp : Word)
    (m : Memory) (vec out : Word) (cap : Nat) (rows : List StackRow) (i : Nat)
    (item ptr : Word) (c : Nat) (bytes : List UInt8) : Prop where
  /-- The contents of the stack. -/
  stack : StackVector m vec out cap rows
  /-- There is no room left. -/
  full : rows.length = cap
  /-- The new block is not too large. -/
  small : cap ≤ 4000256
  /-- The place is in the stack or at its end. -/
  place : i ≤ rows.length
  /-- The headers of the stack are aligned. -/
  outEven : out.toNat % 8 = 0
  /-- So is the header of the stack itself. -/
  vecEven : vec.toNat % 8 = 0
  /-- So is the vector to be copied. -/
  itemEven : item.toNat % 8 = 0
  /-- The header of the stack is on the shared stack. -/
  inside : Part (vec, 24) S
  /-- It is not in the function's frame. -/
  apart : Apart (growRange sp) (vec, 24)
  /-- The vector to be copied. -/
  source : ByteVector m item ptr c bytes
  /-- A stack element has at most 520 bytes. -/
  short : bytes.length ≤ 520
  /-- The header of the vector can be read. -/
  header : Span p.readable item 24
  /-- So can its contents. -/
  contents : Span p.readable ptr bytes.length
  /-- The header is in use. -/
  headerOwned : H.Owned m item 24
  /-- The contents are not on the shared stack. -/
  contentsAway : Apart S (ptr, bytes.length)
  /-- The contents are in use as well. -/
  contentsOwned : H.Owned m ptr bytes.length
  /-- The function does not change the header. -/
  headerClear : ∀ r ∈ growRanges sp vec out cap, Apart r (item, 24)
  /-- Neither does it change the contents. -/
  contentsClear : ∀ r ∈ growRanges sp vec out cap, Apart r (ptr, bytes.length)

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat}
  {base m heap : Memory} {sp vec out item ptr : Word} {mine : List (Word × Nat)}
  {k i cap c : Nat} {rows : List StackRow} {bytes : List UInt8}

/-- The stack is unchanged while only the frame and new blocks change. -/
theorem Insertion.kept (h : Insertion p H S sp m vec out cap rows i item ptr c bytes)
    (frame : StackFrame S 4096 112 sp)
    (work : HeapWork H S base m (stackBlocks out cap rows ++ mine) k)
    (keep : H.Keeps [growRange sp] m heap) : StackVector heap vec out cap rows := by
  refine h.stack.keeps keep (work.owned (r := (vec, 24)) ⟨S, List.mem_cons_self, h.inside⟩)
    (fun b mem => Heap.block_owned (work.live b (List.mem_append_left _ mem)))
    (List.forall_mem_singleton.mpr h.apart) (List.forall_mem_singleton.mpr fun b mem => ?_)
  exact ((work.away b (List.mem_append_left _ mem)).mono_right frame.inside).symm

/-- The vector to be copied is unchanged as well. -/
theorem Insertion.source_kept (h : Insertion p H S sp m vec out cap rows i item ptr c bytes)
    (keep : H.Keeps [growRange sp] m heap) :
    readLE heap item 8 = ptr ∧ readLE heap (item + 8#64) 8 = ptr + word bytes.length ∧
      ShaReply.argument heap ptr (word bytes.length) = bytes := by
  have clear : Clear [growRange sp] item 24 := Clear.apart (r := (item, 24))
    (List.forall_mem_singleton.mpr (h.headerClear _ List.mem_cons_self))
  have clear0 : Clear [growRange sp] item 8 := by simpa using clear.field 0 8 (by decide)
  have value := h.source.count
  refine ⟨(keep.read (h.headerOwned.head 8 (by decide)) clear0).trans h.source.first,
    (keep.read (h.headerOwned.field 8 8 (by decide)) (clear.field 8 8 (by decide))).trans
      h.source.last, (keep.argument (value.symm ▸ h.contentsOwned) ?_).trans h.source.data⟩
  rw [value]
  exact Clear.apart (r := (ptr, bytes.length))
    (List.forall_mem_singleton.mpr (h.contentsClear _ List.mem_cons_self))

end BtcLean.Impl.ISA.RV64.CoreEval
