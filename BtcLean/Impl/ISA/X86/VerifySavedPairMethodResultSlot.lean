import BtcLean.Impl.ISA.X86.VerifySavedPairMethodResultPush
import BtcLean.Impl.ISA.X86.VerifyUnlockTrueSlot

/-!
  # The published true item

  The result is the only occupied vector. Its payload owns the
  single byte that the linked result path copied.

  Checked claims:
  * Both pointer fields and the capacity agree with the one-byte payload.
  * The other three vector slots remain unoccupied.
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

/-- The allocated byte misses the entire four-slot header array. -/
theorem ResultReady.byteGap
    (h : ResultReady flags hash signature key ptr address array origin target u z done t alloc) :
    DisjointRead (poolPayload 2) 1 array 96 := by
  obtain ⟨_, call, _⟩ := h.via
  exact h.byte.apart (Core.StackItems.regionSpan _
    call.inputs.start.resources.2.2.2.2.2.2.1.le)

/-- Publication installs an exact-capacity item with the single byte one. -/
theorem ResultReady.item
    (h : ResultReady flags hash signature key ptr address array origin target u z done t alloc) :
    Core.Output.Holds (putTrue alloc.mem array (poolPayload 2) (sp + 1984#64))
      array (poolPayload 2) (poolPayload 2 + 1) [1] := by
  have gap : DisjointRead array 24 (sp + 1984#64) 24 := h.apart (held (by decide))
  have skip : DisjointRead (sp + 1984#64 + 8) 8 (poolPayload 2) 1 :=
    separate (by decide) (by decide) (by decide)
  have slot : DisjointRead (poolPayload 2) 1 array 24 := by
    simpa using h.byteGap.field 0 24 (by decide)
  have low : DisjointRead (array + 8) 8 (poolPayload 2) 1 := slot.flip.storeField 8 8 (by decide)
  let start := Eval.Payload.sparePrepared alloc.mem array (poolPayload 2) 1
  have init : Core.Output.Header (storeLE 1 start (poolPayload 2) 1) array
      (poolPayload 2) (poolPayload 2) (poolPayload 2 + 1) := by
    apply (Eval.Payload.spareInitial alloc.mem array (poolPayload 2) 1).after
    exact fun i hi => (slot.field i 8 hi).read_store _ _
  refine ⟨(init.setFinish (poolPayload 2 + 1)).after ?_, ?_⟩
  · exact fun i hi => ((gap.flip.storeField 8 8 (by decide)).field i 8 hi).read_store _ _
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  have val : readLE (putTrue alloc.mem array (poolPayload 2) (sp + 1984#64))
      (poolPayload 2) 1 = 1 := by
    rw [putTrue, Eval.Equal.published, skip.read_store, low.read_store, Btcd.RiscV.readByte]
    simp [storeLE]
  rw [Btcd.RiscV.readByte] at val
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) val

/-- The occupied prefix contains exactly the new item. Both the byte
and the four-slot array satisfy their independent ownership checks. -/
theorem ResultReady.stack
    (h : ResultReady flags hash signature key ptr address array origin target u z done t alloc) :
    MainStack permissions live (putTrue alloc.mem array (poolPayload 2) (sp + 1984#64)) sp
      array 4 [(poolPayload 2, [1])] := by
  obtain ⟨_, call, _⟩ := h.via
  have gap : DisjointRead array 24 (sp + 1984#64) 24 := h.apart (held (by decide))
  have buf : DisjointRead (poolPayload 2) 1 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  refine ⟨by simp, by decide, ?_, ?_, ?_, ?_⟩
  · apply Core.Output.Header.setFinish
    apply h.header.after
    intro i hi
    erw [(gap.storeField 8 8 (by decide) |>.field i 8 hi).read_store,
      (buf.field i 8 hi).read_store]
    exact Eval.Payload.sparePrepared_frame _ _ _ _ _ _ (gap.field i 8 hi)
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    rw [show word (24 * 0) = 0#64 from rfl, BitVec.add_zero]
    exact h.item
  · refine ⟨by decide, ?_, trivial⟩
    rw [Core.StackItems.withItems_nil]
    exact Core.StackItems.restrictFresh h.byte fun _ x => .inl (.inl x)
  have slots := Core.StackItems.extendFresh call.inputs.start.resources.2.2.2 h.byteGap
  have same : withItems live [(poolPayload 2, [1])] = withRegion live (poolPayload 2) 1 := by
    funext x
    simp [withItems, withRegion]
  rw [same]
  exact slots

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
