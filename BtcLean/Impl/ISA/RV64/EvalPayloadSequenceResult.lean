import BtcLean.Impl.ISA.RV64.EvalPayloadSequencePosition
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceLoop

/-!
  # The RV64 chronological stack survives release of the reader

  Checked claims:
  * The success store and reader deletion preserve all occupied slots and payloads.
  * The caller observes only the specified output changes outside the frames.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- Reads of the allocated headers and payloads suffice to recover
the entire occupied stack, independently of any reader or temporary. -/
theorem Store.afterReads
    (store : Store p live heap a items array count buf cap)
    (same : ∀ a k, Span (protect live items array count) a k →
      (∀ b n, Span live b n → DisjointRead b n a k) → readLE out a k = readLE heap a k) :
    Appended p live out array count items := by
  obtain ⟨contents, owned, slots⟩ := store.contents
  refine ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 store.fits)
    exact same _ _ ((StackItems.regionSpan _ slots.2.1.1).field i k bound)
      fun _ _ span => (slots.apart (StackItems.prior _ span)).flip.field i k bound
  exact fun _ _ span => same _ _ (span.mono fun _ hx => .inl hx)

/-- The protected headers and payloads survive cleanup from any initial depth. -/
theorem Store.atReturn
    (store : Store p live heap (r 10) items array count buf cap)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (keep : Tokenizer.Keeps (retained live sp items array count) (clearError (r 16) heap) out) :
    Appended p live out array count items := by
  apply store.afterReads
  intro a k span gap
  have low := gap _ _ copy.copy.frame
  have active : Span (retained live sp items array count) a k :=
    ⟨span.1, fun i hi => ⟨span.2 i hi, low i hi⟩⟩
  exact (keep.read active).trans (clearError_read fun nz => gap _ _ (copy.reserved.status nz).1)

/-- The status write and reader release keep the whole header
array and every occupied payload intact. -/
theorem Store.returned
    (store : Store p live heap (r 10) items array count buf cap)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (keep : Tokenizer.Keeps (retained live sp items array count) (clearError (r 16) heap) out) :
    Appended p live out array count items :=
  store.atReturn copy.site keep

/-- The retained stack and preserved reads suffice to recover the
caller postcondition after the interpreter clears the status. -/
theorem Store.success
    (store : Store p live heap (r 10) items array count buf cap)
    (prior : CopiedReads live r sp m heap)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (pc : t.pc = r 1) (abi : GetOp.Restored r t.regs) (ok : t.regs 10 = 1)
    (keep : Tokenizer.Keeps (retained live sp items array count)
      (clearError (r 16) heap) t.mem) :
    Success p live r sp array count items m t := by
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
theorem Position.returned
    (state : Position p live base sp guard canary stop r m items array count buf cap cursor s j)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (pc : t.pc = r 1) (abi : GetOp.Restored r t.regs) (ok : t.regs 10 = 1)
    (keep : Tokenizer.Keeps (retained live sp items array count)
      (clearError (r 16) s.mem) t.mem) :
    Success p live r sp array count items m t :=
  state.stack.success state.frame.prior copy pc abi ok keep

/-- The live stack, its capacity and the caller-visible bytes satisfy
the interpreter postcondition after the checked return. -/
theorem Current.returned
    (state : Current p live base sp guard canary stop r m items array count buf cap cursor s)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (pc : t.pc = r 1) (abi : GetOp.Restored r t.regs) (ok : t.regs 10 = 1)
    (keep : Tokenizer.Keeps (retained live sp items array count)
      (clearError (r 16) s.mem) t.mem) :
    Success p live r sp array count items m t :=
  state.position.returned copy.site pc abi ok keep

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
