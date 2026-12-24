import BtcLean.Impl.ISA.RV64.SeparatorSite
import BtcLean.Impl.ISA.RV64.SeparatorCopy
import BtcLean.Impl.ISA.RV64.GoAppend
import BtcLean.Impl.ISA.Spend.ScriptSeparators

/-!
  # The loop states of RV64 removeOpcodeRaw

  The loop passes through its head and through the return of the tokenizer.
  Each state couples the registers and the saved words with the removal
  invariant on the script bytes. The output buffer exists only after the
  first separator.

  Checked claims:
  * Writes in the stack area keep the output buffer.
  * Changes that spare the bytes in use keep the memory facts.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- What the runtime knows about the caller's bytes at the entry. -/
structure Owned (H : GoHeap) (m : Memory) (c : Call) (size : Nat) : Prop where
  /-- The stack area is in use. -/
  area : Span (H.live m) (c.sp - 104) 329
  /-- The runtime's records lie outside the stack area. -/
  records : ∀ x, H.records x → c.Off x
  /-- An allocation leaves the routine's frame and the argument slots alone. -/
  frame : Span (H.Safe c.sp m) c.sp 225
  /-- It leaves the other inputs alone. -/
  reads : Reads (H.Safe c.sp m) c size
  /-- It leaves the code alone. -/
  code : ∀ t ∈ texts, Span (H.Safe c.sp m) t.1 t.2.size
  /-- There is room for a buffer as large as the script. -/
  room : H.charge size ≤ H.room m

/-- The output pointer is nil before the first separator. After it, the
pointer addresses a fresh buffer that starts with the output. -/
structure Output (p : Permissions) (H : GoHeap) (old : Memory) (buf : Word) (size : Nat)
    (out : List UInt8) (changed : Bool) (m : Memory) : Prop where
  /-- The pointer is set exactly after the first separator. -/
  mode : buf ≠ 0 ↔ changed = true
  /-- The buffer can be read. -/
  read : changed = true → Span p.readable buf size
  /-- The buffer can be written. -/
  write : changed = true → Span p.writable buf size
  /-- The buffer was free at the entry. -/
  fresh : changed = true → ∀ i, i < size → ¬H.live old (buf + BitVec.ofNat 64 i)
  /-- The buffer is in use now. -/
  live : changed = true → ∀ i, i < size → H.live m (buf + BitVec.ofNat 64 i)
  /-- Only the buffer was taken. -/
  grown : H.Grown (if changed then H.charge size else 0) old m
  /-- The buffer starts with the output. -/
  stored : changed = true → Stored buf out m

/-- What holds at every place of the loop. -/
structure Running (p : Permissions) (H : GoHeap) (c : Call) (code : List UInt8)
    (m : Memory) (out : List UInt8) (changed : Bool) (buf : Word) (s : State) : Prop where
  /-- The stack pointer is the frame base. -/
  stack : s.regs 2 = c.sp
  /-- The goroutine register is unchanged. -/
  thread : s.regs 27 = c.thread
  /-- The memory facts of the call. -/
  held : Held c code s.mem
  /-- Safe bytes that belong to the caller are unchanged. -/
  kept : ∀ x, H.Safe c.sp m x → c.Spared x → s.mem x = m x
  /-- The output so far. -/
  output : Output p H m buf code.length out changed s.mem

/-- The loop head before a tokenizer call. -/
structure Head (p : Permissions) (H : GoHeap) (c : Call) (code : List UInt8)
    (m : Memory) (pos : Nat) (out : List UInt8) (changed : Bool) (buf : Word) (s : State) : Prop
    extends Running p H c code m out changed buf s where
  /-- The removal invariant. -/
  plan : Spend.Stripping code pos out changed
  /-- Execution is at the loop head. -/
  pc : s.pc = btcdRV64RemoveOpcodeRawBase + 158
  /-- The tokenizer stands at the cursor. -/
  input : Input s.mem (c.sp + 88) c.src btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier code pos c.cap
  /-- The tokenizer address. -/
  tok : s.regs 5 = c.sp + 88
  /-- The previous boundary. -/
  last : s.regs 6 = word pos
  /-- The output pointer. -/
  bufAt : s.regs 7 = buf
  /-- The output capacity. -/
  capAt : changed = true → s.regs 8 = word code.length
  /-- The output length. -/
  lenAt : changed = true → s.regs 9 = word out.length

/-- The words that the loop saves before the tokenizer call. -/
structure Locals (sp buf : Word) (size pos len : Nat) (changed : Bool) (m : Memory) : Prop where
  /-- The output pointer. -/
  buf : readLE m (sp + 176) 8 = buf
  /-- The boundary before the call. -/
  last : signed32 (readLE m (sp + 52) 4) = (pos : Int)
  /-- The output length. -/
  len : changed = true → readLE m (sp + 56) 8 = word len
  /-- The output capacity. -/
  room : changed = true → readLE m (sp + 64) 8 = word size

variable {p : Permissions} {H : GoHeap} {c : Call} {code out : List UInt8}
  {m old heap : Memory} {size : Nat} {changed : Bool} {buf x : Word}

/-- A free byte lies outside the stack area. -/
theorem Owned.off (owned : Owned H m c size) (free : ¬H.live m x) : c.Off x := by
  unfold Call.Off
  by_contra! inside
  have bad := owned.area.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact free bad

/-- A step in the stack area keeps the runtime's view. -/
theorem Owned.quiet (owned : Owned H old c size) (writes : Changes c.writes m heap) :
    H.Grown 0 m heap :=
  .plain fun x mine => writes x (Call.off_outside (owned.records x mine))

/-- A step in the stack area keeps the output. -/
theorem Output.after (h : Output p H old buf size out changed m) (owned : Owned H old c size)
    (room : out.length ≤ size) (writes : Changes c.writes m heap) :
    Output p H old buf size out changed heap where
  mode := h.mode
  read := h.read
  write := h.write
  fresh := h.fresh
  live yes i hi := (Owned.quiet owned writes).live _ (h.live yes i hi)
  grown := by simpa using h.grown.trans (owned.quiet writes)
  stored yes i hi := (writes _ (Call.off_outside (owned.off
    (h.fresh yes i (hi.trans_le room))))).trans (h.stored yes i hi)

/-- A change that spares all safe bytes keeps the memory facts. -/
theorem Held.spared (held : Held c code m) (owned : Owned H old c code.length)
    (same : ∀ x, H.Safe c.sp old x → heap x = m x) : Held c code heap := by
  refine held.kept same owned.reads ?_ ?_ owned.code
  · simpa using owned.frame.field 0 8 (by decide)
  exact owned.frame.field 200 25 (by decide)

end BtcLean.Impl.ISA.RV64.Separators
