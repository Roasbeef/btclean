import BtcLean.Impl.ISA.RV64.StackCopyAlloc

/-!
  # The first nonempty RV64 Script stack element

  The stack helper copies the reader's data into a distinct allocation.
  It needs two operator new responses and, for more than one byte, a
  resolved memmove. None of these contracts specifies a Script result.

  Checked claims:
  * For any payload of 1 to 520 bytes from an unallocated main stack,
    the linked helper returns with exactly one vector holding that data.
  * The two vector allocations are distinct from the original live
    source and each other.
  * The saved caller and protected memory outside the helper frame and
    main stack header survive the return.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias fn sp guard canary fresh buf : Word} {n : Nat}
  {r : Nat → Word} {m heap : Memory} {bytes : List UInt8}

/-- The resolved import is required only for a payload longer than
one byte. Its stub and jump slot remain live across both allocations. -/
def Bulk (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (n : Nat) (m : Memory) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    DisjointRead sp 112 (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead sp 112 (bias + coreRV64MemmoveSlot) 8 ∧
    ∀ header, StackMove.Allocation live p header →
      Memmove.Runtime p (withHeader live header) fn response

/-- After both allocations the resolved stub and jump slot retain
their linked contents, separate from the new element header. -/
theorem Bulk.after (lib : Bulk p live response bias fn sp n m)
    (kept : Heap.Preserved live sp 112 m heap) (alloc : StackMove.Allocation live p fresh) :
    Import p (withHeader live fresh) response bias fn fresh n heap := by
  intro many
  obtain ⟨⟨mapped, ex, read, value, bit⟩, code, gap, slot, safe, runtime⟩ := lib many
  exact ⟨⟨kept.mapped code gap mapped, ex, read, (kept _ _ slot safe).trans value, bit⟩,
    runtime fresh alloc, Heap.Fresh.apart alloc slot⟩

/-- The only external calls are the two allocations and a single
resolved memmove if the payload has more than one byte. -/
def Calls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf fresh ptr : Word) (n : Nat) (s u : State) : Prop :=
  ∃ second, Both p live response base sp fresh ptr n s second ∧
    ViaCopy p (withHeader live fresh) response base fn sp buf ptr n second u

/-- The linked helper copies a represented nonempty source into a
fresh stack element, checks the guard and returns to the actual
caller with its saved registers and disjoint live reads intact. -/
theorem returns_payload
    (env : Inputs p live m r (bias + coreRV64StackCopyBase) sp guard canary)
    (empty : Output.Header m (r 10) 0 0 0)
    (payload : Output.Holds m (r 12) buf (buf + word bytes.length) bytes)
    (src : Span live buf bytes.length) (read : Span p.readable buf bytes.length)
    (gap : DisjointRead sp 112 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (header : Runtime p live response (bias + coreRV64StackCopyBase) sp
      ⟨bias + coreRV64StackCopyBase, r, m⟩)
    (data : DataRuntime p live response (bias + coreRV64StackCopyBase) sp bytes.length
      ⟨bias + coreRV64StackCopyBase, r, m⟩)
    (lib : Bulk p live response bias fn sp bytes.length m) :
    ∃ fresh ptr u, Calls p live response (bias + coreRV64StackCopyBase) fn sp buf fresh ptr
        bytes.length ⟨bias + coreRV64StackCopyBase, r, m⟩ u ∧
      StackMove.Allocation live p fresh ∧
      Heap.Fresh (withHeader live fresh) p.readable p.writable 0 0 ptr bytes.length ∧
      Returns p u (Filled live r sp fresh ptr m bytes) := by
  obtain ⟨fresh, regs, heap, first, alloc, storage, held, saved, kept⟩ :=
    allocate env empty payload src gap pos bound header data
  have source := sourceAfter env payload src gap kept
  have aligned : fresh.toNat % 8 = 0 := by have := alloc.2.2.1; omega
  have liveSrc := priorLive fresh src
  obtain ⟨u, move, copy⟩ :=
    copyPayload (env.code.after kept).mapped read storage.2.1 liveSrc storage.1.2.2
      (storage.apart liveSrc) env.source.2.1 env.source.2.2.1 alloc.2.1 aligned
      source.1.2.1 source.1.1 pos bound held rfl env.exec env.aligned (lib.after kept alloc)
  exact ⟨fresh, regs 10, u, ⟨_, first, move⟩, alloc, storage,
    returns_copied env alloc storage src source saved kept copy⟩

end BtcLean.Impl.ISA.RV64.StackCopy
