import BtcLean.Impl.ISA.X86.StackCopyRelocate

/-!
  # Growing and populating the x86-64 stack before deletion

  From the reached allocation request, the helper grows the array,
  constructs the new item and relocates all earlier headers.
  The old storage remains live through this prefix.

  Checked claims:
  * The checked continuation establishes both the prior headers and
    the new element before the release of the original array.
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

/-- At helper entry the runtime must answer the two actual allocations.
The import is needed only for a multiple-byte payload. -/
def GrowthRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (count n : Nat) (start : State) : Prop :=
  let base := bias + coreAMD64StackCopyBase
  AllocatorAt p live response base sp (base + 540) (48 * count) start ∧
    PayloadAllocator p live response base sp count n start ∧
    GrowBulk p live response bias fn sp count n start.mem

/-- After the two allocation calls, the selected transfer and the
relocation loop use one continuous trace to the old-array release. -/
def ViaGrowth (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf array ptr : Word) (count n : Nat) (s t : State) : Prop :=
  ∃ data copied, Grown p live response base sp array ptr count n s data ∧
    ViaCopy p (withBuffer live array (48 * count)) response base fn sp buf ptr n data copied ∧
    CheckedTrace p copied t

/-- From a full nonempty stack and its checked growth request, the
helper doubles the backing allocation, copies the new item and moves
all old headers before requesting deletion of the old array. -/
theorem fromRequest
    (code : Heap.Image live sp 112 m (bias + coreAMD64StackCopyBase) coreAMD64StackCopy)
    (entry : Heap.Image live sp 112 m (bias + coreAMD64StackCopyBase + 0x33d460)
      coreAMD64OperatorNew)
    (exec : UserSpan p.executable (bias + coreAMD64StackCopyBase) coreAMD64StackCopy.size)
    (frame : Span live sp 120) (read : UserSpan p.readable sp 112)
    (write : UserSpan p.writable sp 112)
    (source : Span live (r 2) 24) (safe : DisjointRead sp 112 (r 2) 24)
    (access : UserSpan p.readable (r 2) 24) (payload : Output.Holds m (r 2) buf limit bytes)
    (src : Span live buf bytes.length) (readable : UserSpan p.readable buf bytes.length)
    (gap : DisjointRead sp 112 buf bytes.length)
    (old : Span live beginPtr (24 * count))
    (sep : DisjointRead sp 112 beginPtr (24 * count))
    (available : UserSpan p.readable beginPtr (24 * count))
    (more : 0 < count) (bounded : count ≤ 1000)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (path : CheckedTrace p ⟨bias + coreAMD64StackCopyBase, r, f, m, fs⟩ t)
    (request : GrowthRequest p (bias + coreAMD64StackCopyBase) sp fs canary beginPtr count r m t)
    (runtime : GrowthRuntime p live response bias fn sp count bytes.length
      ⟨bias + coreAMD64StackCopyBase, r, f, m, fs⟩) :
    let base := bias + coreAMD64StackCopyBase
    ∃ array ptr u,
      ViaGrowth p live response base fn sp buf array ptr count bytes.length
        ⟨base, r, f, m, fs⟩ u ∧
      DataAllocation live p array (48 * count) ∧
      DataAllocation (withBuffer live array (48 * count)) p ptr bytes.length ∧
      BeforeRelease live base sp fs canary beginPtr array ptr count r m bytes u := by
  obtain ⟨header, data, lib⟩ := runtime
  obtain ⟨array, regs, flags, out, grown, alloc, storage, held, top, slot, length, prev⟩ :=
    allocateGrowth code entry exec frame read write source safe access payload src gap
      more pos bound path request header data
  obtain ⟨u, via, copied⟩ := copyGrowth (f := flags) (fs := fs)
    code exec frame read write request.2.2.2.2.1 source safe access payload src readable gap
    more pos bound lib prev alloc storage held top rfl slot length
  obtain ⟨_, t, steps, ready⟩ := relocateGrowth code exec frame old sep available src gap
    payload.2 more bounded prev alloc storage copied
  exact ⟨array, regs 0, t, ⟨_, u, grown, via, steps⟩, alloc, storage, ready⟩

end BtcLean.Impl.ISA.X86.StackCopy
