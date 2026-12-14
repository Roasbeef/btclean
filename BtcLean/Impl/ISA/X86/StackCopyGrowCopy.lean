import BtcLean.Impl.ISA.X86.StackCopyGrow

/-!
  # Copying the new x86-64 item into a growing stack

  The insertion slot sits after the earlier headers. No alignment
  stronger than the linked unaligned vector stores require is needed.
  The import path is used only when the source has multiple bytes.

  Checked claims:
  * The inline and bulk copies retain both iterators and the array base.
  * The copied data and preserved reads meet at the same end update.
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

open BtcLean.Impl.ISA.SpendImages

/-- When the source has more than one byte the resolved memmove import
copies the data while retaining the full new array and previous live set. -/
def GrowBulk (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (count n : Nat) (m : Memory) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size ∧
    DisjointRead sp 112 (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size ∧
    Span live (bias + coreAMD64MemmoveSlot) 8 ∧
    DisjointRead sp 112 (bias + coreAMD64MemmoveSlot) 8 ∧
    ∀ array, DataAllocation live p array (48 * count) →
      Memmove.Runtime p (withBuffer live array (48 * count)) fn response

/-- The header writes, call spills and allocation responses leave
the loaded stub and the resolved address intact. -/
theorem GrowBulk.after (lib : GrowBulk p live response bias fn sp count n m)
    (kept : Heap.Preserved live sp 112 m heap) (alloc : DataAllocation live p array (48 * count))
    (more : 0 < count) (bulk : 1 < n) :
    Memmove.Resolved p bias fn
      (pushed (prepared heap (array + word (24 * count)) ptr n)
        sp (bias + coreAMD64StackCopyBase) n) ∧
    Memmove.Runtime p (withBuffer live array (48 * count)) fn response := by
  obtain ⟨resolved, code, away, slot, free, runtime⟩ := lib bulk
  refine ⟨resolvedAfter resolved code away slot free ?_, runtime array alloc⟩
  intro a k span gap
  unfold pushed
  rw [(Output.narrow gap (by decide : 8 ≤ 112)).read_store,
    (gap.storeField 16 8 (by decide)).read_store,
    prepared_frame _ _ _ _ _ _ ((arraySlot alloc more).2 span), kept _ _ span gap]

/-- The linked copy reaches the end-pointer update with every byte
of the source in the new payload buffer. The reader's capacity is
independent of the count actually copied. -/
theorem copyGrowth
    (code : Heap.Image live sp 112 m (bias + coreAMD64StackCopyBase) coreAMD64StackCopy)
    (exec : UserSpan p.executable (bias + coreAMD64StackCopyBase) coreAMD64StackCopy.size)
    (frame : Span live sp 120) (read : UserSpan p.readable sp 112)
    (write : UserSpan p.writable sp 112) (aligned : sp.toNat % 16 = 8)
    (source : Span live (r 2) 24) (safe : DisjointRead sp 112 (r 2) 24)
    (access : UserSpan p.readable (r 2) 24) (payload : Output.Holds m (r 2) buf limit bytes)
    (src : Span live buf bytes.length) (readable : UserSpan p.readable buf bytes.length)
    (gap : DisjointRead sp 112 buf bytes.length)
    (more : 0 < count) (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (lib : GrowBulk p live response bias fn sp count bytes.length m)
    (prev : WaitingAt live sp canary (word (2 * count)) r m heap)
    (alloc : DataAllocation live p array (48 * count))
    (storage : DataAllocation (withBuffer live array (48 * count)) p ptr bytes.length)
    (acquired : AcquiredAt r regs beginPtr count array (array + word (24 * count)))
    (top : regs 4 = sp + 8) (dest : regs 0 = ptr)
    (slot : readLE heap (sp + 16#64) 8 = r 2)
    (length : readLE heap (sp + 32#64) 8 = word bytes.length) :
    ∃ t, ViaCopy p (withBuffer live array (48 * count)) response (bias + coreAMD64StackCopyBase)
        fn sp buf ptr bytes.length ⟨bias + coreAMD64StackCopyBase + 206, regs, f, heap, fs⟩ t ∧
      CopiedAt (withBuffer live array (48 * count)) (bias + coreAMD64StackCopyBase)
        beginPtr count array sp fs (array + word (24 * count)) buf ptr bytes.length r
        (prepared heap (array + word (24 * count)) ptr bytes.length) t := by
  have item := sourceAfterAt source safe payload src gap prev.1
  have image := code.after prev.1
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, path, next, tls, ready, fl, state⟩ :=
    prepareDataAt (f := f) (fs := fs) image.mapped top acquired slot length dest read
      access (arraySlot alloc more).1 item.1 pos bound exec
  dsimp only at next tls ready fl state
  subst thread mem flags
  have mapped := Eval.preserve path image.mapped exec
  have sub : ∀ a, live a → withBuffer live array (48 * count) a := fun _ h => .inl h
  have input := src.mono sub
  by_cases single : bytes.length = 1
  · rw [ite_eq_left single] at next
    subst pc
    have small := storage
    rw [single] at ready readable small input path mapped
    obtain ⟨_, t, run, finish, seg, done, copy⟩ :=
      inlineByteAt (fs := fs) mapped ready readable small.2.1 (Heap.Fresh.apart small input) exec
    refine ⟨t, ?_⟩
    rw [single, ViaCopy, ite_eq_left rfl]
    refine ⟨path.trans run, finish, seg, done, ?_, copy.2⟩
    intro a k span _
    exact copy.1 a k (Heap.Fresh.apart small span)
  · rw [ite_eq_right single] at next
    subst pc
    have bulk : 1 < bytes.length := by omega
    obtain ⟨loaded, runtime⟩ := lib.after (ptr := ptr) prev.1 alloc more bulk
    obtain ⟨t, via, result⟩ :=
      bulkCopyAt (f := .compare true (word bytes.length) 1) (fs := fs)
        mapped ready exec read write aligned (frame.mono sub) (code.span.mono sub)
        input readable gap storage bulk bound loaded runtime
    refine ⟨t, ?_, result⟩
    rw [ViaCopy, ite_eq_right single] at via ⊢
    obtain ⟨back, move, tail⟩ := via
    exact ⟨back, move.prepend path, tail⟩

end BtcLean.Impl.ISA.X86.StackCopy
