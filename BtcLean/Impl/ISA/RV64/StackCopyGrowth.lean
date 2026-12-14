import BtcLean.Impl.ISA.RV64.StackCopyGrown

/-!
  # Appending a nonempty payload at a full RV64 Script stack

  The linked helper allocates a larger array, constructs the last
  element, relocates all previous elements and releases the old array.
  Only operator new, the resolved bulk copy for longer payloads and
  sized delete receive external responses.

  Checked claims:
  * For one to 1,000 previous elements and one to 520 bytes, the
    helper returns with the exact old header sequence and new bytes.
  * Capacity doubles. The element count increases by one. All saved
    registers and the caller's disjoint live memory are restored.
  * The release may overwrite the old allocation.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive freshPrior)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base sp guard canary old dest buf ptr : Word} {count n cap : Nat}
  {m heap : Memory} {r regs : Nat → Word} {s t : State} {bytes : List UInt8}

variable {bias fn : Word}

/-- The trace to the release has two allocation responses and,
only for payloads longer than one byte, a resolved library copy. -/
def ToRelease (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp old dest buf ptr : Word) (count n : Nat) (s t : State) : Prop :=
  ∃ start copied,
    ViaGrowth p live response base sp old dest ptr count n s start ∧
    ViaCopy p (bothArrays live old dest count) response base fn sp buf ptr n start copied ∧
    CheckedTrace p copied t ∧ t.pc = base + 230

/-- The response at the mapped release is required only after the
two allocations and the reached copy and relocation paths. -/
def GrowRelease (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp old buf : Word) (count n : Nat) (s : State) : Prop :=
  ∀ dest ptr t,
    ToRelease p live response base fn sp old dest buf ptr count n s t →
    Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count) →
    Heap.Fresh (bothArrays live old dest count) p.readable p.writable 0 0 ptr n →
    Span (fun a => ¬afterMove live dest ptr count n a) old (24 * count) →
    ReleaseRuntime p (afterMove live dest ptr count n) response base sp old count t

/-- The helper returns from a push onto a full stack with doubled
capacity, the previous headers in order and the exact appended payload.
The only runtime transitions are the reached allocations, optional
memmove and one release at the old size. -/
theorem returns_growth
    (env : GrowthInputs p live m r (bias + coreRV64StackCopyBase) sp guard canary old count)
    (payload : Output.Holds m (r 12) buf (buf + word cap) bytes)
    (src : Span live buf bytes.length) (read : Span p.readable buf bytes.length)
    (gap : DisjointRead sp 112 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (header : GrowRuntime p (beforeMove live old count) response
      (bias + coreRV64StackCopyBase) sp count ⟨bias + coreRV64StackCopyBase, r, m⟩)
    (data : GrowDataRuntime p live response (bias + coreRV64StackCopyBase) sp old
      count bytes.length ⟨bias + coreRV64StackCopyBase, r, m⟩)
    (lib : GrowthBulk p live response bias fn sp old count bytes.length m)
    (runtime : GrowRelease p live response (bias + coreRV64StackCopyBase) fn sp old buf
      count bytes.length ⟨bias + coreRV64StackCopyBase, r, m⟩) :
    let base := bias + coreRV64StackCopyBase
    ∃ dest ptr t back,
      ToRelease p live response base fn sp old dest buf ptr count bytes.length ⟨base, r, m⟩ t ∧
      Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count) ∧
      Heap.Fresh (bothArrays live old dest count) p.readable p.writable 0 0 ptr bytes.length ∧
      Span (fun a => ¬afterMove live dest ptr count bytes.length a) old (24 * count) ∧
      ViaRelease p (afterMove live dest ptr count bytes.length) response base sp old count t back ∧
      Returns p back (Grown live r sp old dest ptr count m bytes) := by
  obtain ⟨dest, rs, heap, alloc, array, storage, held, saved, kept⟩ :=
    allocateLarger env payload src gap pos bound header data
  obtain ⟨copied, copy, intact, done⟩ :=
    copyLarger env payload src read gap pos bound array storage held rfl saved kept lib
  obtain ⟨t, loop, state⟩ := moveLarger env array storage intact done
  have path : ToRelease p live response (bias + coreRV64StackCopyBase) fn sp old dest buf
      (rs 10) count bytes.length ⟨bias + coreRV64StackCopyBase, r, m⟩ t :=
    ⟨_, copied, alloc, copy, loop, state.1⟩
  have free := (releaseSpans env.array array storage).2.2
  obtain ⟨back, deleted, result⟩ :=
    returns_rearranged env array storage state (runtime _ _ _ path array storage free)
  exact ⟨dest, rs 10, t, back, path, array, storage, free, deleted, result⟩

end BtcLean.Impl.ISA.RV64.StackCopy
