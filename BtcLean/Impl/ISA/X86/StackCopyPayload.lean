import BtcLean.Impl.ISA.X86.StackCopyMove

/-!
  # Copy the bytes of a nonempty x86-64 stack element

  The single-byte path needs no library assumptions. Longer payloads
  use the import at the helper's relocation bias.

  Checked claims:
  * The two paths converge with every byte copied, the same end
    pointer operands, and the earlier live bytes intact outside the
    nested call slots.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State}


/-- The link and length spills affect only the bottom 24 bytes.
The linked stub and its jump slot remain mapped at the call. -/
theorem Bulk.after (lib : Bulk p live response bias fn sp n m)
    (kept : Heap.Preserved live sp 112 m heap) (alloc : StackMove.Allocation live p fresh)
    (bulk : 1 < n) :
    Memmove.Resolved p bias fn
      (pushed (prepared heap fresh ptr n) sp (bias + coreAMD64StackCopyBase) n) ∧
    Memmove.Runtime p (withHeader live fresh) fn response := by
  obtain ⟨resolved, code, away, slot, free, runtime⟩ := lib bulk
  refine ⟨resolvedAfter resolved code away slot free ?_, runtime fresh alloc⟩
  intro a k live gap
  unfold pushed
  rw [(Output.narrow gap (by decide : 8 ≤ 112)).read_store,
    (gap.storeField 16 8 (by decide)).read_store,
    prepared_frame _ _ _ _ _ _ (Heap.Fresh.apart alloc live), kept _ _ live gap]

/-- Starting at the second allocation return, the linked copy reaches
the publication block with the source bytes in the new allocation. -/
theorem copyPayload {bytes : List UInt8}
    (env : Inputs p live m r (bias + coreAMD64StackCopyBase) sp fs canary)
    (payload : Output.Holds m (r 2) buf (buf + word bytes.length) bytes)
    (src : Span live buf bytes.length) (read : UserSpan p.readable buf bytes.length)
    (gap : DisjointRead sp 112 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (lib : Bulk p live response bias fn sp bytes.length m)
    (prev : Waiting live sp canary r m heap)
    (alloc : StackMove.Allocation live p fresh)
    (storage : DataAllocation (withHeader live fresh) p ptr bytes.length)
    (acquired : Acquired r regs fresh) (top : regs 4 = sp + 8) (dest : regs 0 = ptr)
    (slot : readLE heap (sp + 16#64) 8 = r 2)
    (length : readLE heap (sp + 32#64) 8 = word bytes.length) :
    ∃ t, ViaCopy p (withHeader live fresh) response (bias + coreAMD64StackCopyBase)
        fn sp buf ptr bytes.length ⟨bias + coreAMD64StackCopyBase + 206, regs, f, heap, fs⟩ t ∧
      Copied (withHeader live fresh) (bias + coreAMD64StackCopyBase) sp fs fresh buf ptr
        bytes.length r (prepared heap fresh ptr bytes.length) t := by
  have item := sourceAfter env payload src gap prev.1
  have image := env.code.after prev.1
  have access : UserSpan p.readable sp 112 := by simpa using env.read.field 0 112 (by decide)
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, path, next, tls, ready, fl, state⟩ :=
    prepareData (f := f) (fs := fs) image.mapped top acquired slot length dest access
      env.source.2.1 alloc.2.1 item.1 pos bound env.exec
  dsimp only at next tls ready fl state
  subst thread mem flags
  have mapped := Eval.preserve path image.mapped env.exec
  have source := priorLive fresh src
  by_cases single : bytes.length = 1
  · rw [ite_eq_left single] at next
    subst pc
    have small := storage
    rw [single] at ready read small source
    rw [single] at path mapped
    obtain ⟨_, t, run, finish, seg, done, copy⟩ :=
      inlineByte (fs := fs) mapped ready read small.2.1 (Heap.Fresh.apart small source) env.exec
    refine ⟨t, ?_⟩
    rw [single, ViaCopy, ite_eq_left rfl]
    refine ⟨path.trans run, finish, seg, done, ?_, copy.2⟩
    intro a k span _
    exact copy.1 a k (Heap.Fresh.apart small span)
  · rw [ite_eq_right single] at next
    subst pc
    have bulk : 1 < bytes.length := by omega
    obtain ⟨loaded, runtime⟩ := lib.after (ptr := ptr) prev.1 alloc bulk
    obtain ⟨t, via, result⟩ :=
      bulkCopy (f := .compare true (word bytes.length) 1) (fs := fs)
        mapped ready env.exec access env.write env.aligned (priorLive fresh env.frame)
        (priorLive fresh env.code.span) source read gap storage bulk bound loaded runtime
    refine ⟨t, ?_, result⟩
    rw [ViaCopy, ite_eq_right single] at via ⊢
    obtain ⟨back, move, tail⟩ := via
    exact ⟨back, move.prepend path, tail⟩

end BtcLean.Impl.ISA.X86.StackCopy
