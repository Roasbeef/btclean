import BtcLean.Impl.ISA.X86.EvalPayloadReserve

/-!
  # Growing a full x86-64 stack by copy

  Resuming the checked request at offset 540 allows the allocator
  to return an array twice the size of the old stack. The separate
  payload request uses the live header and the byte length.

  Checked claims:
  * The old iterators and spill slots survive the first response.
  * The next insertion slot is a writable 24-byte subrange of the array.
-/
namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open Eval.Payload (GrowthRequest withBuffer bufferLive)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn beginPtr array limit : Word} {n count : Nat}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

/-- A response is required only for a reached request with the
actual allocator, canonical stack alignment, link and byte count. -/
def AllocatorAt (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp link : Word) (size : Nat) (start : State) : Prop :=
  ∀ call, CheckedTrace p start call → call.pc = base + 0x33d460 →
    Mapped call.pc coreAMD64OperatorNew call.mem →
    UserSpan p.executable call.pc coreAMD64OperatorNew.size → call.regs 4 = sp →
    sp.toNat % 16 = 8 → readLE call.mem sp 8 = link → call.regs 7 = word size →
    ∃ t, response call = some t ∧ GetOp.Resumes live call t ∧
      DataAllocation live p (t.regs 0) size

/-- Only after the reached header allocation can the payload request
require a response. The complete new array then belongs to the live set. -/
def PayloadAllocator (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (count n : Nat) (start : State) : Prop :=
  ∀ array mid, ViaNew p live response (base + 0x33d460) (base + 540) sp
      (word (48 * count)) array start mid →
    DataAllocation live p array (48 * count) →
    AllocatorAt p (withBuffer live array (48 * count)) response base sp (base + 206) n mid

/-- The new element starts just after the old range. It lies in
writable fresh memory but need not itself be 16-byte aligned. -/
theorem arraySlot (alloc : DataAllocation live p array (48 * count)) (pos : 0 < count) :
    UserSpan p.writable (array + word (24 * count)) 24 ∧
    ∀ {a : Word} {k : Nat}, Span live a k → DisjointRead (array + word (24 * count)) 24 a k :=
  ⟨alloc.2.1.field (24 * count) 24 (by omega),
    fun h => (alloc.apart h).storeField (24 * count) 24 (by omega)⟩

/-- The checked first request and response keep the source pointer,
exact doubled element capacity, saved registers and live caller bytes. -/
theorem allocateArray (frame : Span live sp 120)
    (path : CheckedTrace p s t)
    (request : GrowthRequest p base sp fs canary beginPtr count r m t)
    (runtime : AllocatorAt p live response base sp (base + 540) (48 * count) s) :
    ∃ (regs : Nat → Word) (flags : Flags) (out : Memory),
      ViaNew p live response (base + 0x33d460) (base + 540) sp (word (48 * count)) (regs 0)
        s ⟨base + 540, regs, flags, out, fs⟩ ∧
      DataAllocation live p (regs 0) (48 * count) ∧ PendingAt beginPtr count r regs ∧
      regs 4 = sp + 8 ∧ readLE out (sp + 16#64) 8 = r 2 ∧
      WaitingAt live sp canary (word (2 * count)) r m out := by
  obtain ⟨site, image, ex, stack, aligned, link, size, tls, held, src, cap, outside, saved⟩ :=
    request
  obtain ⟨⟨addr, regs, flags, out, thread⟩, reply, resume, fresh⟩ :=
    runtime t path site image ex stack aligned link size
  obtain ⟨back, top, segment, keepRegs, keep⟩ := id resume
  dsimp only at back top segment keepRegs keep fresh
  rw [stack, link] at back
  rw [stack] at top
  rw [tls] at segment
  subst addr thread
  refine ⟨regs, flags, out, ⟨t, _, path, site, image, ex, stack, link, size, reply,
    resume, rfl, .refl⟩, fresh, ?_, top, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [PendingAt, keepRegs]
    exact held
  · exact (keep.read (frame.field 16 8 (by decide))).trans src
  · exact (Heap.of_framed outside).respond keep
  · have same (off : Word) (fits : off.toNat + 8 ≤ 120) :
        readLE out (sp + off) 8 = readLE t.mem (sp + off) 8 :=
      keep.read (by simpa using frame.field off.toNat 8 fits)
    simp (disch := decide) only [Saved, same]
    exact saved
  · exact (keep.read (frame.field 24 8 (by decide))).trans cap

end BtcLean.Impl.ISA.X86.StackCopy
