import BtcLean.Impl.ISA.X86.StackCopyArray

/-!
  # Two allocations after a full x86-64 stack

  The first request has reached the allocator. Its result determines
  the slot to clear. The second allocation uses the actual nonempty
  source length and cannot alias any byte of the new array.

  Checked claims:
  * The two recorded requests lead to the linked copy branch.
  * The caller, source and capacity survive the two allocations.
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

/-- The two allocation links and the corresponding capacities belong
to the same trace. The second response protects the whole first block. -/
def Grown (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array ptr : Word) (count n : Nat) (s t : State) : Prop :=
  ∃ mid,
    ViaNew p live response (base + 0x33d460) (base + 540) sp (word (48 * count)) array s mid ∧
    ViaNew p (withBuffer live array (48 * count)) response (base + 0x33d460)
      (base + 206) sp (word n) ptr mid t

/-- The reached header allocation, followed by the checked payload
request and its response, leaves the slot, byte length and source
ready for the linked copy. The reader can have spare capacity. -/
theorem allocateGrowth
    (code : Heap.Image live sp 112 m base coreAMD64StackCopy)
    (entry : Heap.Image live sp 112 m (base + 0x33d460) coreAMD64OperatorNew)
    (exec : UserSpan p.executable base coreAMD64StackCopy.size)
    (frame : Span live sp 120) (read : UserSpan p.readable sp 112)
    (write : UserSpan p.writable sp 112)
    (source : Span live (r 2) 24) (safe : DisjointRead sp 112 (r 2) 24)
    (access : UserSpan p.readable (r 2) 24) (payload : Output.Holds m (r 2) buf limit bytes)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (more : 0 < count) (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (path : CheckedTrace p ⟨base, r, f, m, fs⟩ t)
    (request : GrowthRequest p base sp fs canary beginPtr count r m t)
    (header : AllocatorAt p live response base sp (base + 540) (48 * count)
      ⟨base, r, f, m, fs⟩)
    (data : PayloadAllocator p live response base sp count bytes.length ⟨base, r, f, m, fs⟩) :
    ∃ (array : Word) (regs : Nat → Word) (flags : Flags) (out : Memory),
      Grown p live response base sp array (regs 0) count bytes.length
        ⟨base, r, f, m, fs⟩ ⟨base + 206, regs, flags, out, fs⟩ ∧
      DataAllocation live p array (48 * count) ∧
      DataAllocation (withBuffer live array (48 * count)) p (regs 0) bytes.length ∧
      AcquiredAt r regs beginPtr count array (array + word (24 * count)) ∧
      regs 4 = sp + 8 ∧ readLE out (sp + 16#64) 8 = r 2 ∧
      readLE out (sp + 32#64) 8 = word bytes.length ∧
      WaitingAt live sp canary (word (2 * count)) r m out := by
  obtain ⟨regs, flags, heap, first, alloc, pending, top, stored, prev⟩ :=
    allocateArray frame path request header
  obtain ⟨dest, apart⟩ := arraySlot alloc more
  have item := sourceAfterAt source safe payload src gap prev.1
  obtain ⟨loc, _, ex, _, aligned, _⟩ := request
  rw [loc] at ex
  have target := (ex.2 0 (by decide +kernel)).1
  rw [BitVec.add_zero] at target
  obtain ⟨_, ⟨pc, rs, fl, mem, thread⟩, run, site, segment, stack, size, held, value⟩ :=
    requestDataAt (f := flags) (fs := fs) (code.after prev.1).mapped top pending stored rfl
      (BitVec.add_comm _ _) read write access dest item.1 pos bound (apart source) target exec
  dsimp only at site segment stack size held value
  subst pc thread mem
  obtain ⟨link, slot, length, keep⟩ := requested_slotsAt (base := base) frame apart stored
    bytes.length
  have image := Eval.preserve run (entry.after prev.1).mapped ex
  obtain ⟨⟨addr, result, ff, out, seg⟩, reply, resume, storage⟩ :=
    data _ _ first alloc _ run rfl image ex stack aligned link size
  obtain ⟨back, rsp, tls, kept, unchanged⟩ := id resume
  dsimp only at back rsp tls kept unchanged storage
  rw [stack, link] at back
  rw [stack] at rsp
  subst addr seg
  refine ⟨_, result, ff, out, ⟨_, first, _, _, run, rfl, image, ex, stack, link,
    size, reply, resume, rfl, .refl⟩, alloc, storage, ?_, rsp, ?_, ?_, ?_⟩
  · simp (disch := decide) only [AcquiredAt, kept]
    exact held
  · exact (unchanged.read ((frame.field 16 8 (by decide)).mono (fun _ h => .inl h))).trans slot
  · exact (unchanged.read ((frame.field 32 8 (by decide)).mono (fun _ h => .inl h))).trans length
  apply prev.after frame
  intro a j span sep spill
  exact (unchanged.read (span.mono fun _ h => .inl h)).trans (keep a j span sep spill)

end BtcLean.Impl.ISA.X86.StackCopy
