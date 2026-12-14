import BtcLean.Impl.ISA.X86.EvalPayloadSequenceStack

/-!
  # Protected storage at the last x86-64 reader release

  The reader may own more bytes than the last token uses. Its
  entire allocation and the retired helper frame can be reused
  without losing the caller, stack array or payloads.

  Checked claims:
  * Both retired intervals lie outside the protected set.
  * The final position and status writes, pushed return link and
    release response leave the entire represented stack intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap out : Memory}
  {base sp low fs err canary ret data stop array buf last a : Word} {items : Items}
  {k n cap count : Nat} {response : State → Option State} {s t : State}

/-- Any part of the occupied storage outside the retired scratch
area remains protected through the final reader release. -/
theorem protectedSpan (span : Span (occupied live array count items) a n)
    (gap : DisjointRead (low + 16) 112 a n) :
    Span (protect live low array count items) a n :=
  ⟨span.1, fun i hi => ⟨span.2 i hi, gap i hi⟩⟩

/-- The release preserves the caller's live spans outside scratch. -/
theorem callerSpan (array : Word) (count : Nat) (items : Items)
    (span : Span live a n) (gap : DisjointRead (low + 16) 112 a n) :
    Span (protect live low array count items) a n :=
  protectedSpan (span.mono fun _ hx => .inl (.inl hx)) gap

/-- The runtime may reuse both the reader's full capacity and all
112 bytes of the helper frame below its pushed return word. -/
theorem Stack.free (stored : Stack p live m array count items buf cap)
    (frame : Span live (low + 16) 120) :
    Span (fun x => ¬protect live low array count items x) buf cap ∧
    Span (fun x => ¬protect live low array count items x) (low + 16) 112 := by
  refine ⟨stored.reader.1.2.2.mono fun _ h kept => h kept.1, ?_⟩
  refine ⟨by have := frame.1; omega, ?_⟩
  intro i hi kept
  have gap := kept.2
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at gap
  omega

/-- The position increment, optional status, release link and
runtime response preserve the occupied stack and its allocations. -/
theorem Stack.returned (stored : Stack p live heap array count items buf cap)
    (env : Inputs p live m r base sp low fs err canary data k)
    (stable : Heap.Preserved (protect live low array count items)
      (sp - 8) 8 (reportSuccess (increment heap sp) err) out) :
    Appended p live out array count items := by
  have link : Span live (sp - 8) 8 := by
    rw [linkAt env.copy.depth]
    exact env.copy.frame.field 112 8 (by decide)
  have scratch : Span live (low + 16) 112 := by
    simpa using env.copy.frame.field 0 112 (by decide)
  refine (stored.after stored.reader ?_).stored
  intro a j span gap
  exact (stable _ _ (protectedSpan span (gap _ _ scratch)) (gap _ _ link)).trans
    (final_read (gap _ _ (env.reserved.frame.field 108 4 (by decide)))
      fun nz => gap _ _ (env.reserved.status nz).1)

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
