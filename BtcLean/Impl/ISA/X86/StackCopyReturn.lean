import BtcLean.Impl.ISA.X86.StackCopyFilled

/-!
  # Return from inserting the first nonempty stack element

  The copied bytes and live memory suffice for both copy paths.
  The epilogue checks the saved guard and reloads the caller's
  registers after the last stack update.

  Checked claims:
  * The helper makes two allocation calls, copies the bytes and
    returns a one-element stack with its original caller frame.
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


/-- After either copy the helper publishes the element, checks the
guard and returns with the source bytes in fresh storage. -/
theorem returns_copied {bytes : List UInt8} {t : State}
    (env : Inputs p live m r base sp fs canary)
    (payload : Output.Holds m (r 2) buf (buf + word bytes.length) bytes)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (prev : Waiting live sp canary r m heap)
    (alloc : StackMove.Allocation live p fresh)
    (storage : DataAllocation (withHeader live fresh) p ptr bytes.length)
    (copy : Copied (withHeader live fresh) base sp fs fresh buf ptr bytes.length r
      (prepared heap fresh ptr bytes.length) t) :
    Returns p t (Filled live r sp fs fresh ptr m bytes) := by
  have items := filled env payload src gap prev alloc storage copy
  have now : Waiting live sp canary r m t.mem := by
    apply prev.after env.frame
    intro a j range away _
    exact (copy.2.2.2.1 a j (priorLive fresh range) away).trans
      (prepared_frame _ _ _ _ a j (Heap.Fresh.apart alloc range))
  obtain ⟨pc, regs, f, before, thread⟩ := t
  obtain ⟨next, tls, held, _⟩ := copy
  dsimp only at next tls held now items
  subst pc thread
  have mapped := (env.code.after now.1).mapped
  obtain ⟨_, _, output, sep, _⟩ := env.output
  obtain ⟨key, guard, val, safe, outKey⟩ := env.key
  have access : UserSpan p.readable sp 112 := by simpa using env.read.field 0 112 (by decide)
  have away : DisjointRead fresh 24 sp 112 :=
    (Output.narrow (Heap.Fresh.apart alloc env.frame).flip (by decide)).flip
  obtain ⟨_, ⟨addr, rs, flags, mem, segment⟩, run, dest, thread, cur, installed⟩ :=
    publish (f := f) (fs := fs) mapped held now.2.2 access output alloc.2.1 away env.exec
  dsimp only at dest thread cur installed
  subst addr segment
  have preserve (a : Word) (j : Nat) (range : Span live a j)
      (outside : DisjointRead (r 7) 24 a j) : readLE mem a j = readLE before a j := by
    rw [installed, published, Output.install_frame _ _ _ _ _ _ outside, filledHeader,
      ((Heap.Fresh.apart alloc range).storeField 8 8 (by decide)).read_store]
  have caller (a : Word) (j : Nat) (range : Span live a j) (gap : DisjointRead sp 112 a j)
      (o : DisjointRead (r 7) 24 a j) : readLE mem a j = readLE m a j :=
    (preserve a j range o).trans (now.1 a j range gap)
  have finalGuard := (caller _ _ key safe outKey).trans val
  have slot : readLE mem (sp + 112#64) 8 = readLE m (r 4) 8 := by
    rw [env.stack]
    exact caller _ _ (env.frame.field 112 8 (by decide)) (link_apart sp)
      (sep.field 112 8 (by decide))
  apply Returns.prepend run
  obtain ⟨last, after, path, ret, step, link, fsEq, restored, same⟩ :=
    cleanup (f := flags) (Eval.preserve run mapped env.exec) env.stack cur
      (now.2.1.after env.frame sep (fun a j h o _ => preserve a j h o)) env.read guard
      finalGuard slot env.link env.exec
  refine ⟨last, after, path, ret, step, link, fsEq, restored, ?_⟩
  rw [same]
  exact ⟨installed.symm ▸ items.1, installed.symm ▸ items.2, caller⟩

/-- For a nonempty payload of at most 520 bytes the first insertion
returns the same bytes through a new stack and a new byte buffer.
Only lengths above one use the resolved library copy. -/
theorem returns_payload {bytes : List UInt8}
    (env : Inputs p live m r (bias + coreAMD64StackCopyBase) sp fs canary)
    (empty : Output.Header m (r 7) 0 0 0)
    (payload : Output.Holds m (r 2) buf (buf + word bytes.length) bytes)
    (src : Span live buf bytes.length) (read : UserSpan p.readable buf bytes.length)
    (gap : DisjointRead sp 112 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (header : Runtime p live response (bias + coreAMD64StackCopyBase) sp
      ⟨bias + coreAMD64StackCopyBase, r, f, m, fs⟩)
    (data : DataRuntime p live response (bias + coreAMD64StackCopyBase) sp bytes.length
      ⟨bias + coreAMD64StackCopyBase, r, f, m, fs⟩)
    (lib : Bulk p live response bias fn sp bytes.length m) :
    ∃ fresh ptr u, Calls p live response (bias + coreAMD64StackCopyBase)
        fn sp buf fresh ptr bytes.length ⟨bias + coreAMD64StackCopyBase, r, f, m, fs⟩ u ∧
      StackMove.Allocation live p fresh ∧
      DataAllocation (withHeader live fresh) p ptr bytes.length ∧
      Returns p u (Filled live r sp fs fresh ptr m bytes) := by
  obtain ⟨fresh, regs, flags, heap, first, alloc, storage, held, top, dest, len, prev⟩ :=
    allocate env empty payload src gap pos bound header data
  obtain ⟨u, run, copy⟩ := copyPayload (f := flags) env payload src read gap pos bound lib
    prev alloc storage held top rfl dest len
  exact ⟨fresh, regs 0, u, ⟨_, first, run⟩, alloc, storage,
    returns_copied env payload src gap prev alloc storage copy⟩

end BtcLean.Impl.ISA.X86.StackCopy
