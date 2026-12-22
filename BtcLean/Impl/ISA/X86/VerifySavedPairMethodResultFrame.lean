import BtcLean.Impl.ISA.X86.VerifySavedPairMethodResultSlot
import BtcLean.Impl.ISA.X86.VerifyUnlockTrueFrame
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedFalse

/-!
  # The verifier and backup after publication

  Keep the original verifier and its conditional backup separate
  from the reused comparison byte and the first stack slot.

  Checked claims:
  * The result writes preserve the same caller and final loop reads.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Core.SequencePool renaming payload → poolPayload

variable {req : State}

/-- The first slot, reserved byte and pushed link are outside each
other live read away from the main vector's occupied end. -/
theorem ResultReady.kept
    (h : ResultReady flags hash signature key ptr address array origin target u z done t alloc)
    {a : Word} {n : Nat} (span : Span live a n)
    (lo : DisjointRead (sp - 8) 8 a n) (main : DisjointRead (sp + 1984#64 + 8) 8 a n) :
    readLE (putTrue alloc.mem array (poolPayload 2) (sp + 1984#64)) a n = readLE t.mem a n :=
  (putTrue_read _ (h.apart span) (h.byte.apart (span.mono fun _ x => .inl (.inl x)))
    main).trans (h.keep span lo)

/-- Both real callers survive the allocation, slot stores and copy. -/
theorem ResultReady.callerAfter
    (h : ResultReady flags hash signature key ptr address array origin target u z done t alloc) :
    Original flags signature key origin
      (putTrue alloc.mem array (poolPayload 2) (sp + 1984#64)) := by
  obtain ⟨_, call, _⟩ := h.via
  have byte : DataAllocation reserved permissions (poolPayload 2) 1 :=
    Core.StackItems.extendFresh (Core.StackItems.restrictFresh h.byte
      (fun _ x => .inl (.inl x))) (separate (by decide) (by decide) (by decide))
  apply call.inputs.caller.after
  intro a n safe
  have slot := call.inputs.separateSlot safe.1
  have link : DisjointRead (sp - 8) 8 a n := safe.2.1.storeField 4096 8 (by decide)
  rw [putTrue_read _ slot (byte.apart safe.1) (safe.2.2.2.2.1.storeField 8 8 (by decide)),
    h.mem, link.read_store, clearedFrame _ _ _ _ slot]

/-- Publishing the one-byte result leaves the original interpreter
fields and external reads exactly as they were at the helper return. -/
theorem ResultReady.readAfter
    (h : ResultReady flags hash signature key ptr address array origin target u z done t alloc) :
    ComparedReads done.mem (putTrue alloc.mem array (poolPayload 2) (sp + 1984#64)) := by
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
