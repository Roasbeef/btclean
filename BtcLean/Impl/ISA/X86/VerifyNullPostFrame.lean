import BtcLean.Impl.ISA.X86.VerifyNullPostPush

/-!
  # Preserving the original x86-64 frames during the false push

  The vacant first slot is separate from both callers and from the
  optional P2SH backup. The checked stores advance the occupied end
  while leaving the four-slot capacity unchanged.

  Checked claims:
  * The sole result vector consists of three null pointers.
  * The interpreter can recover its loop fields and both callers.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash key : List UInt8} {flags : Script.Flags} {origin done t : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The main array is separate from the backup interval as well as
the caller's live addresses. -/
theorem NullPost.reservedSlots (h : NullPost flags hash key origin done) :
    StackCopy.DataAllocation reserved permissions (Core.SequencePool.headers 4) 96 :=
  Core.StackItems.extendFresh h.resources.2 (separate (by decide) (by decide) (by decide))

/-- The result header is disjoint from every protected backup read. -/
theorem NullSignatureConsumed.separateSlot (h : NullSignatureConsumed flags hash key origin done t)
    {a : Word} {n : Nat} (span : Span reserved a n) :
    DisjointRead (Core.SequencePool.headers 4) 24 a n := by
  simpa using (h.start.reservedSlots.apart span).storeField 0 24 (by decide)

/-- Publishing a null result advances the occupied end by one
slot and leaves its three header words zero. -/
theorem NullSignatureConsumed.falseSlot (h : NullSignatureConsumed flags hash key origin done t) :
    let array := Core.SequencePool.headers 4
    Core.Output.Header (falseMemory t.mem array) (sp + 1984#64) array
      (array + 24) (array + 96#64) ∧
    Core.Output.Header (falseMemory t.mem array) array 0 0 0 := by
  let array := Core.SequencePool.headers 4
  have gap : DisjointRead array 24 (sp + 1984#64) 24 := h.apart (held (by decide))
  have item := Eval.Payload.spareInitial (StackCopy.cleared t.mem array) array 0 0
  constructor
  · apply Core.Output.Header.setFinish
    apply h.head.after
    intro i hi
    erw [(gap.storeField 8 8 (by decide) |>.field i 8 hi).read_store]
    exact initializedFrame _ _ _ _ (gap.field i 8 hi)
  apply (item.setFinish 0).after
  exact fun i hi => ((gap.flip.storeField 8 8 (by decide)).field i 8 hi).read_store _ _

/-- Both original callers and the optional saved pair survive
publication of the null result. -/
theorem NullSignatureConsumed.callerAfter (h : NullSignatureConsumed flags hash key origin done t) :
    NullOriginal flags key origin (falseMemory t.mem (Core.SequencePool.headers 4)) :=
  h.caller.after fun _ _ safe =>
    falseRead _ (h.separateSlot safe.1) (safe.2.2.2.2.1.storeField 8 8 (by decide))

/-- All loop fields and external reads retain their values from
the helper's actual return. -/
theorem NullSignatureConsumed.readAfter (h : NullSignatureConsumed flags hash key origin done t) :
    ComparedReads done.mem (falseMemory t.mem (Core.SequencePool.headers 4)) := by
  refine ⟨fun _ _ safe => (falseRead _ (h.apart safe.1.1)
    (safe.1.2.2.1.storeField 1992 8 (by decide))).trans (h.reads.1 _ _ safe), ?_⟩
  intro off k fit
  have main : DisjointRead (sp + 1984#64 + 8) 8 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  have span : Span live sp 1856 := held (by decide)
  refine Eq.trans ?_ (h.reads.2 _ _ fit)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    falseRead t.mem (h.apart (span.field off.toNat k fit)) (main.field off.toNat k fit)

/-- The final reader state, branch depth and interpreter arguments
survive consumption of the two operands and publication of false. -/
theorem NullSignatureConsumed.control (h : NullSignatureConsumed flags hash key origin done t) :
    FalseControl (falseMemory t.mem (Core.SequencePool.headers 4)) := by
  have same := h.readAfter.2
  have c := h.start.control
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    all_goals simp (disch := decide) only [Eval.References, same]
    exacts [c.fields.refs, c.fields.last, c.fields.active, c.fields.version, c.fields.main,
      c.fields.status, c.fields.alt]
  all_goals simp (disch := decide) only [Core.Output.Header, BitVec.add_assoc,
    BitVec.reduceAdd, same]
  exacts [c.one, c.balanced, c.charge, c.iter, c.buffer]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
