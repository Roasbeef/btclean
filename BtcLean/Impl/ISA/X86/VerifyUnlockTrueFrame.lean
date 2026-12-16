import BtcLean.Impl.ISA.X86.VerifyUnlockTrueSlot

/-!
  # The x86-64 CHECKSIG result preserves the surrounding frame

  Only the pushed link and the new item can change the caller's
  memory in addition to the occupied end of the stack.

  Checked claims:
  * Both return frames and all protected interpreter reads survive publication.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The first slot, reserved byte and pushed link are outside each
other live read away from the main vector's occupied end. -/
theorem TrueReady.kept
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep)
    {a : Word} {n : Nat} (span : Span live a n)
    (lo : DisjointRead (sp - 8) 8 a n) (main : DisjointRead (sp + 1984#64 + 8) 8 a n) :
    readLE (putTrue alloc.mem array (payload 2) (sp + 1984#64)) a n = readLE t.mem a n :=
  (putTrue_read _ (h.apart span) (h.byte.apart (span.mono fun _ x => .inl (.inl x)))
    main).trans (h.keep span lo)

/-- Both real callers survive the allocation, slot stores and copy. -/
theorem TrueReady.callerAfter
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep) :
    Caller (putTrue alloc.mem array (payload 2) (sp + 1984#64)) := by
  obtain ⟨_, call, _⟩ := h.via
  exact call.inputs.caller.after fun _ _ area link _ main _ =>
    h.kept area (link.storeField 4096 8 (by decide)) (main.storeField 8 8 (by decide))

/-- Publishing the one-byte result leaves the original interpreter
fields and external reads exactly as they were at the helper return. -/
theorem TrueReady.readAfter
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep) :
    ComparedReads done.mem (putTrue alloc.mem array (payload 2) (sp + 1984#64)) := by
  obtain ⟨_, call, _⟩ := h.via
  have keep := call.inputs.reads
  refine ⟨fun _ _ safe => (h.kept safe.1.1 (safe.2.storeField 4096 8 (by decide))
    (safe.1.2.2.1.storeField 1992 8 (by decide))).trans (keep.1 _ _ safe), ?_⟩
  intro off n fit
  have main : DisjointRead (sp + 1984#64 + 8) 8 sp 1856 :=
    separate (by decide) (by decide) (by decide)
  have gap : DisjointRead (sp - 8) 8 sp 1856 := separate (by decide) (by decide) (by decide)
  have span : Span live sp 1856 := held (by decide)
  refine Eq.trans ?_ (keep.2 _ _ fit)
  simpa only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    h.kept (span.field off.toNat n fit) (gap.field off.toNat n fit) (main.field off.toNat n fit)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
