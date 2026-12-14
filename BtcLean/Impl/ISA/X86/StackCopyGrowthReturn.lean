import BtcLean.Impl.ISA.X86.StackCopyAppended

/-!
  # Appending a payload to a full x86-64 stack

  The helper allocates a larger array, copies the new item and
  moves the old headers before releasing their previous storage.
  The runtime answers only the allocations, the resolved bulk
  transfer for a longer item and the sized delete.

  Checked claims:
  * The linked return grows the stack by one and doubles its capacity.
  * The new array holds every old header and the new payload in order.
  * The old allocation need not survive the release.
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

variable {low old : Word}

/-- The runtime need only respond to the sized delete reached after
the two allocations and the selected transfer and relocation paths.
It protects both new allocations and may overwrite the old array. -/
def GrowRelease (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp old buf : Word) (count n : Nat) (s : State) : Prop :=
  ∀ array ptr t,
    ViaGrowth p (beforeMove live old count) response base fn sp buf array ptr count n s t →
    t.pc = base + 333 →
    DataAllocation (beforeMove live old count) p array (48 * count) →
    DataAllocation (bothArrays live old array count) p ptr n →
    Span (fun a => ¬afterMove live array ptr count n a) old (24 * count) →
    ReleaseRuntime p (afterMove live array ptr count n) response base sp old count t

/-- Appending one to 520 bytes at a full stack of one to 1,000
elements doubles the capacity, preserves every old header, and
returns the new payload in fresh storage. The request for the old
array's release uses exactly its old base and byte count. -/
theorem returns_growth
    (env : GrowthInputs p live m r bias low fs canary old count)
    (payload : Output.Holds m (r 2) buf limit bytes)
    (src : Span live buf bytes.length) (read : UserSpan p.readable buf bytes.length)
    (gap : DisjointRead (low + 16) 112 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (runtime : GrowthRuntime p (beforeMove live old count) response bias fn (low + 16)
      count bytes.length ⟨bias + coreAMD64StackCopyBase, r, f, m, fs⟩)
    (release : GrowRelease p live response (bias + coreAMD64StackCopyBase) fn (low + 16) old buf
      count bytes.length ⟨bias + coreAMD64StackCopyBase, r, f, m, fs⟩) :
    let base := bias + coreAMD64StackCopyBase
    let sp := low + 16
    ∃ array ptr t back,
      ViaGrowth p (beforeMove live old count) response base fn sp buf array ptr count
        bytes.length ⟨base, r, f, m, fs⟩ t ∧ t.pc = base + 333 ∧
      DataAllocation (beforeMove live old count) p array (48 * count) ∧
      DataAllocation (bothArrays live old array count) p ptr bytes.length ∧
      Span (fun a => ¬afterMove live array ptr count bytes.length a) old (24 * count) ∧
      ViaRelease p (afterMove live array ptr count bytes.length) response base sp old count t back ∧
      Returns p back (Appended live r sp fs old array ptr count m bytes) := by
  obtain ⟨array, ptr, t, via, alloc, storage, ready⟩ :=
    toRelease env payload src read gap pos bound runtime
  have free := (releaseSpans env.array alloc storage).2.2
  obtain ⟨back, deleted, result⟩ :=
    returns_relocated env alloc storage ready (release _ _ _ via ready.1 alloc storage free)
  exact ⟨array, ptr, t, back, via, ready.1, alloc, storage, free, deleted, result⟩

end BtcLean.Impl.ISA.X86.StackCopy
