import BtcLean.Impl.ISA.RV64.ExecutePatternReserve

/-!
  # The linked byte-slice allocation entry on RV64

  Checked claims:
  * The trampoline calls makeslice with the selected continuation,
    a one-byte element, zero initial length and the given capacity.
  * The target and descriptor are both mapped in the reached memory.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

variable {live : Word → Prop} {old cap : Word}

/-- A new byte slice with zero length is requested at this exact
link, with the actual descriptor and allocation entry in memory. -/
structure ByteRequest (p : Permissions) (sp g ra cap : Word) (t : State) : Prop where
  /-- The linked target is runtime.makeslice. -/
  pc : t.pc = btcdRV64MakeSliceBase
  /-- The caller supplies the site-specific return link. -/
  link : t.regs 1 = ra
  /-- The caller passes this stack pointer. -/
  stack : t.regs 2 = sp
  /-- The caller's current goroutine is unchanged. -/
  thread : t.regs 27 = g
  /-- The element type is the pinned Go byte descriptor. -/
  ptr : t.regs 10 = btcdRV64ByteTypeBase
  /-- The slice initially contains no elements. -/
  empty : t.regs 11 = 0
  /-- The third argument is the number of bytes to reserve. -/
  size : t.regs 12 = cap
  /-- The entry bytes are mapped. -/
  mapped : Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice t.mem
  /-- The entry is executable. -/
  ex : TextAccess p btcdRV64MakeSliceBase btcdRV64MakeSlice.size
  /-- The complete element descriptor is installed. -/
  elem : Mapped btcdRV64ByteTypeBase btcdRV64ByteType t.mem
  /-- The element descriptor is readable. -/
  read : Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size
  /-- The stride in the descriptor is one byte. -/
  stride : readLE t.mem (t.regs 10) 8 = 1

/-- The actual trampoline preserves all three slice arguments and
the selected link. The descriptor's size word is read from memory. -/
theorem byteJump (support : StackSetup p live old m)
    (elem : Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
      (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size))
    (back : r 1 = ra) (top : r 2 = sp) (thread : r 27 = g)
    (ptr : r 10 = btcdRV64ByteTypeBase) (len : r 11 = 0) (size : r 12 = cap) :
    CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, r, m⟩
      (fun t => ByteRequest p sp g ra cap t ∧ t.mem = m) := by
  have mapped := support.jump.1
  have ex := support.jump.2.1
  have stride := Text.readText (by decide +kernel) elem.1 0 8 (by decide +kernel)
  rw [BitVec.add_zero] at stride
  rv_block mapped
  have one : readLE m (r 10) 8 = 1 := by rw [ptr, stride]; decide +kernel
  exact ⟨_, .refl, ⟨rfl, back, top, thread, ptr, len, size, support.allocator.1,
    support.allocator.2.1, elem.1, elem.2.1, one⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
