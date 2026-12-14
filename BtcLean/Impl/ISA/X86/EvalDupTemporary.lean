import BtcLean.Impl.ISA.X86.EvalDupAllocate

/-!
  # The prepared x86-64 OP_DUP temporary

  The checked allocation and header writes precede the second
  read of the inherited slot. The old header must remain live
  even though the stack growth call will later release it.

  Checked claims:
  * Both old cursors and their byte length survive the allocation.
  * The selected copy path starts with two equal temporary cursors
    and an exact capacity.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {count : Nat} {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

/-- Before publication the spill, link and temporary stores
preserve every external live read disjoint from those slots. -/
abbrev Before (live : Word → Prop) (sp old : Word) (m out : Memory) (count : Nat := 1) :=
  SpareKept (protectedAt live sp old count) sp (sp + 736#64) m out

/-- The protected array includes the original final slot. -/
theorem Source.original (env : Source p live m bias sp low fs canary stack old buf bytes count) :
    Span (protectedAt live sp old count) (lastSlot old count) 24 ∧
      DisjointRead (sp - 8) 8 (lastSlot old count) 24 := by
  have stored := env.storage
  have span : Span (protectedAt live sp old count) old (24 * count) :=
    bufferLive (StackItems.restrictFresh stored (fun _ h => h.1))
  have pos := env.depth
  rw [lastSlot_eq]
  exact ⟨span.field _ _ (by omega),
    (linkGap env.caller.depth (stored.apart env.caller.frame).flip).field _ _ (by omega)⟩

/-- The allocation and temporary setup retain the caller's main
header and the argument slot that points to it. -/
theorem Source.stackAt (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (kept : Before live sp old m out count) :
    readLE out (sp + 160#64) 8 = stack ∧ Output.Header out stack old (lastSlot old count + 24)
      (lastSlot old count + 24) := by
  have free := (above env.caller.depth).storeField 16 120 (by decide)
  have spans := env.protect env.frame.2.2.1 free
  have outer := env.caller.output
  have gap := outer.2.2.2.storeField 16 120 (by decide)
  refine ⟨(kept _ _ (spans.field 160 8 (by decide)) ((spareLink sp).field 160 8 (by decide))
    (DisjointRead.atOffsets sp (by decide))).trans env.arg, env.head.after ?_⟩
  intro i hi
  exact kept _ _ ((env.protect outer.1 gap).field i 8 hi) ((linkGap env.caller.depth gap).field
    i 8 hi) ((env.frame.2.2.2.1.field 736 24 (by decide)).flip.field i 8 hi)

/-- After charging OP_DUP, the reached allocation and initialization
set the comparison flags from the original slot's reloaded length. -/
theorem temporary (env : Source p live m bias sp low fs canary stack old buf bytes count)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (runtime : Allocator p live response bias sp old bytes.length
      ⟨site bias, r, f, m, fs⟩ count) :
    ∃ (ptr : Word) (rs : Nat → Word) (out : Memory),
      Allocated p live response bias sp old ptr bytes.length ⟨site bias, r, f, m, fs⟩
        ⟨if bytes.length = 1 then site bias + 3007 else site bias + 143,
          rs, .compare true (word bytes.length) 1, out, fs⟩ count ∧
      DataAllocation (beforeMove live old count) p ptr bytes.length ∧
      rs 4 = sp ∧ rs 5 = sp + 1840 ∧ rs 12 = r 12 ∧ rs 1 = ptr ∧ rs 6 = buf ∧
      rs 0 = word bytes.length ∧ Before live sp old m out count ∧
      Output.Header out (sp + 736#64) ptr ptr (ptr + word bytes.length) := by
  obtain ⟨rs, flags, heap, via, alloc, cur, fp, obj, len, slot, kept⟩ :=
    acquire env top bp runtime
  obtain ⟨code, ex, text⟩ := env.code
  have atNew := via.mapped code ex text
  have target : (site bias + 3007).toNat < 2 ^ 47 := by
    rw [site, BitVec.add_assoc]
    exact (env.exec.2 9663 (by decide +kernel)).1
  have same := env.item.1.after (out := heap) fun i hi =>
    kept _ _ (env.original.1.field i 8 hi) (env.original.2.field i 8 hi)
      (env.temporary.2.1.field i 8 hi)
  obtain ⟨_, ⟨pc, regs, ff, mem, tls⟩, prep, addr, seg, rsp, frame, saved, dst, src,
      size, cmp, initial⟩ :=
    prepare (f := flags) (fs := fs) (m := heap) atNew cur fp env.aligned rfl len slot
      env.frame.2.1 env.read env.temporary.2.1 same.1 same.2.1
      env.size.1 env.size.2 target ex
  dsimp only at addr seg rsp frame saved dst src size cmp initial
  subst pc tls ff mem
  refine ⟨rs 0, regs, _, via.append prep, alloc, rsp, frame, saved.trans obj, dst, src, size,
    ?_, Payload.spareInitial ..⟩
  exact fun a k region safe gap =>
    (Payload.sparePrepared_frame _ _ _ _ a k gap).trans (kept _ _ region safe gap)

end BtcLean.Impl.ISA.X86.Eval.Dup
