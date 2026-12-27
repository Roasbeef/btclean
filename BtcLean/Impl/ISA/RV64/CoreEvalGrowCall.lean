import BtcLean.Impl.ISA.Core.StackRows
import BtcLean.Impl.ISA.RV64.CoreEvalGrowMove
import BtcLean.Impl.ISA.RV64.CoreGrantStorage

/-!
  # The call that grows the script stack on RV64

  The caller passes the stack, the end of its last header and the vector
  to be copied. The stack lies in the frame of VerifyScript. The vector
  may be a local variable or a constant of the program.

  Checked claims:
  * The stack and the vector lie outside the function's own frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell sp back vec out item ptr : Word} {mine rs news : List (Word × Nat)}
  {k cap c : Nat} {g : Nat → Word} {u : State} {rows : List StackRow} {bytes : List UInt8}

/-- The frame of the function with the stack below it. -/
def growRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 4096, 4208)

/-- Everything that the function may change. -/
def growRanges (sp vec out : Word) (cap : Nat) : List (Word × Nat) :=
  growRange sp :: (vec, 24) :: scriptBlocks out (24 * cap)

/-- The entry of the growing insertion. -/
structure GrowCall (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (cell sp : Word)
    (g : Nat → Word) (m : Memory) (back vec out : Word) (cap : Nat) (rows : List StackRow)
    (item ptr : Word) (c : Nat) (bytes : List UInt8) (u : State) : Prop where
  /-- The call. -/
  call : Calling (sp + 112#64) g m growEntry back u
  /-- The return address is even. -/
  even : back.toNat % 2 = 0
  /-- A0: the stack. -/
  dst : u.regs 10 = vec
  /-- A1: the end of the last header. -/
  pos : u.regs 11 = out + word (24 * rows.length)
  /-- A2: the vector to be copied. -/
  src : u.regs 12 = item
  /-- The contents of the stack. -/
  stack : StackVector u.mem vec out cap rows
  /-- There is no room left. -/
  full : rows.length = cap
  /-- The new block is not too large. -/
  small : cap ≤ 4000256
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
  source : ByteVector u.mem item ptr c bytes
  /-- A stack element has at most 520 bytes. -/
  short : bytes.length ≤ 520
  /-- The header of the vector can be read. -/
  header : Span p.readable item 24
  /-- So can its contents. -/
  contents : Span p.readable ptr bytes.length
  /-- The header is in use. -/
  headerOwned : H.Owned u.mem item 24
  /-- The contents are not on the shared stack. -/
  contentsAway : Apart S (ptr, bytes.length)
  /-- The contents are in use as well. -/
  contentsOwned : H.Owned u.mem ptr bytes.length
  /-- The function does not change the header. -/
  headerClear : ∀ r ∈ growRanges sp vec out cap, Apart r (item, 24)
  /-- Neither does it change the contents. -/
  contentsClear : ∀ r ∈ growRanges sp vec out cap, Apart r (ptr, bytes.length)

/-- A slot of the frame lies in the range of the function. -/
theorem growRange_slot (o : Word) (n : Nat) (fit : (o + 4096#64).toNat + n ≤ 4208) :
    Part (sp + o, n) (growRange sp) := by
  have := Part.at_ (s := growRange sp) (o + 4096#64) n fit
  rwa [show (growRange sp).1 + (o + 4096#64) = sp + o by
    change sp - 4096#64 + (o + 4096#64) = sp + o
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

/-- The frame is part of the shared stack. -/
theorem growRange_inside (frame : StackFrame S 4096 112 sp) : Part (growRange sp) S := frame.inside

/-- The stack is unchanged while only the frame and new blocks change. -/
theorem GrowCall.kept (h : GrowCall p H S cell sp g m back vec out cap rows item ptr c bytes u)
    (frame : StackFrame S 4096 112 sp)
    (work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine) k)
    (keep : H.Keeps [growRange sp] u.mem heap) : StackVector heap vec out cap rows := by
  refine h.stack.keeps keep (work.owned (r := (vec, 24)) ⟨S, List.mem_cons_self, h.inside⟩)
    (fun b mem => Heap.block_owned (work.live b (List.mem_append_left _ mem)))
    (List.forall_mem_singleton.mpr h.apart) (List.forall_mem_singleton.mpr fun b mem => ?_)
  exact ((work.away b (List.mem_append_left _ mem)).mono_right frame.inside).symm

/-- The vector to be copied is unchanged as well. -/
theorem GrowCall.source_kept (h : GrowCall p H S cell sp g m back vec out cap rows item ptr c bytes
  u)
    (keep : H.Keeps [growRange sp] u.mem heap) :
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
