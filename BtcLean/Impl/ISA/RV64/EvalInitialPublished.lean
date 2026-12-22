import BtcLean.Impl.ISA.RV64.EvalInitialGrow
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceResult

/-!
  # Keeping the occupied RV64 stack across cleanup

  Checked claims:
  * The status write and reader deletion preserve every occupied header.
  * The caller sees the resulting stack and its original protected inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)
open Sequence

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {base sp guard canary stop cursor buf array a : Word} {r : Nat → Word}
  {m heap out : Memory} {s t : State} {cap count n k j : Nat} {items : Items}

/-- EvalScript returns success with one occupied header per payload,
in script order. Its remaining writes agree with the caller model. -/
def Published (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (sp array : Word) (capacity : Nat) (items : Items) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ items.length ≤ capacity ∧
    Output.Header t.mem (r 10) array (array + word (24 * items.length))
      (array + word (24 * capacity)) ∧
    Entries p live t.mem array capacity items ∧ Eval.Copy.Effects live r sp m t.mem

/-- Reads of the allocated headers and payloads suffice to recover
the entire occupied stack, independently of any reader or temporary. -/
theorem Slots.afterReads
    (store : Slots p live heap a items array count buf cap)
    (same : ∀ a k, Span (protect live items array count) a k →
      (∀ b n, Span live b n → DisjointRead b n a k) → readLE out a k = readLE heap a k) :
    Entries p live out array count items := by
  obtain ⟨contents, owned, slots⟩ := store.contents
  refine ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 store.fits)
    exact same _ _ ((StackItems.regionSpan _ slots.2.1.1).field i k bound)
      fun _ _ span => (slots.apart (StackItems.prior _ span)).flip.field i k bound
  exact fun _ _ span => same _ _ (span.mono fun _ hx => .inl hx)

/-- The protected headers and payloads survive cleanup from any initial depth. -/
theorem Slots.atReturn
    (store : Slots p live heap (r 10) items array count buf cap)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (keep : Tokenizer.Keeps (Sequence.retained live sp items array count)
      (clearError (r 16) heap) out) :
    Entries p live out array count items := by
  apply store.afterReads
  intro a k span gap
  have low := gap _ _ copy.copy.frame
  have active : Span (Sequence.retained live sp items array count) a k :=
    ⟨span.1, fun i hi => ⟨span.2 i hi, low i hi⟩⟩
  exact (keep.read active).trans (clearError_read fun nz => gap _ _ (copy.reserved.status nz).1)

/-- The retained stack and preserved reads suffice to recover the
caller postcondition after the interpreter clears the status. -/
theorem Slots.success
    (store : Slots p live heap (r 10) items array count buf cap)
    (prior : CopiedReads live r sp m heap)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (pc : t.pc = r 1) (abi : GetOp.Restored r t.regs) (ok : t.regs 10 = 1)
    (keep : Tokenizer.Keeps (Sequence.retained live sp items array count)
      (clearError (r 16) heap) t.mem) :
    Published p live r sp array count items m t := by
  have stack := retainedCaller items array count copy.copy.stackVec.1 copy.copy.stackVec.2.2.2.2
  refine ⟨pc, abi, ok, store.fits,
    store.header.after (fun i hi => (keep.read (stack.field i 8 hi)).trans
      (clearError_read (fun nz => (copy.reserved.status nz).2.field i 8 hi))),
    store.atReturn copy keep, ?_⟩
  intro a k span child parent obj
  refine (keep.read (retainedCaller _ _ _ span child)).trans ?_
  apply Numeric.sameClear
  intro i hi
  have fits : i + 1 ≤ k := hi
  have same := prior _ _ (span.field i 1 fits) (child.field i 1 fits)
    (parent.field i 1 fits) (obj.field i 1 fits)
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- A successful return preserves the complete stack independently
of the opcode counter. -/
theorem Loop.returned
    (state : Loop p live base sp guard canary stop r m items array count buf cap cursor s j)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (pc : t.pc = r 1) (abi : GetOp.Restored r t.regs) (ok : t.regs 10 = 1)
    (keep : Tokenizer.Keeps (Sequence.retained live sp items array count)
      (clearError (r 16) s.mem) t.mem) :
    Published p live r sp array count items m t :=
  state.stack.success state.frame.prior copy pc abi ok keep

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
