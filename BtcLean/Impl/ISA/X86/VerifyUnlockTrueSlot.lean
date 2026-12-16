import BtcLean.Impl.ISA.X86.VerifyUnlockTruePush

/-!
  # The checked x86-64 CHECKSIG stack item

  The item has an allocated one-byte payload. Its publication must
  preserve the reader, the main vector capacity and both callers.

  Checked claims:
  * The main stack contains an owned one-byte true item in four physical slots.
  * The stores are confined to the header, the allocated byte and the main end.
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

variable {a : Word} {n : Nat}

omit supplied in
/-- The published item, data and occupied end are the only changes
after receiving the allocated pointer. -/
theorem putTrue_read (m : Memory) (slot : DisjointRead array 24 a n)
    (byte : DisjointRead (payload 2) 1 a n)
    (main : DisjointRead (sp + 1984#64 + 8) 8 a n) :
    readLE (putTrue m array (payload 2) (sp + 1984#64)) a n = readLE m a n := by
  have item : DisjointRead (array + 8) 8 a n := slot.storeField 8 8 (by decide)
  rw [putTrue, Eval.Equal.published, main.read_store, item.read_store, byte.read_store,
    Eval.Payload.sparePrepared_frame _ _ _ _ _ _ slot]

/-- The allocated byte misses the entire four-slot header array. -/
theorem TrueReady.byteGap
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep) :
    DisjointRead (payload 2) 1 array 96 := by
  obtain ⟨_, call, _⟩ := h.via
  exact h.byte.apart (Core.StackItems.regionSpan _
    call.inputs.start.resources.2.2.2.2.2.2.1.le)

/-- Publication installs an exact-capacity item with the single byte one. -/
theorem TrueReady.item
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep) :
    Core.Output.Holds (putTrue alloc.mem array (payload 2) (sp + 1984#64))
      array (payload 2) (payload 2 + 1) [1] := by
  have gap : DisjointRead array 24 (sp + 1984#64) 24 := h.apart (held (by decide))
  have skip : DisjointRead (sp + 1984#64 + 8) 8 (payload 2) 1 :=
    separate (by decide) (by decide) (by decide)
  have slot : DisjointRead (payload 2) 1 array 24 := by
    simpa using h.byteGap.field 0 24 (by decide)
  have low : DisjointRead (array + 8) 8 (payload 2) 1 := slot.flip.storeField 8 8 (by decide)
  let start := Eval.Payload.sparePrepared alloc.mem array (payload 2) 1
  have init : Core.Output.Header (storeLE 1 start (payload 2) 1) array (payload 2) (payload 2)
      (payload 2 + 1) := by
    apply (Eval.Payload.spareInitial alloc.mem array (payload 2) 1).after
    exact fun i hi => (slot.field i 8 hi).read_store _ _
  refine ⟨(init.setFinish (payload 2 + 1)).after ?_, ?_⟩
  · exact fun i hi => ((gap.flip.storeField 8 8 (by decide)).field i 8 hi).read_store _ _
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  have val : readLE (putTrue alloc.mem array (payload 2) (sp + 1984#64)) (payload 2) 1 = 1 := by
    rw [putTrue, Eval.Equal.published, skip.read_store, low.read_store, Btcd.RiscV.readByte]
    simp [storeLE]
  rw [Btcd.RiscV.readByte] at val
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) val

/-- The occupied prefix contains exactly the new item. Both the byte
and the four-slot array satisfy their independent ownership checks. -/
theorem TrueReady.stack
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep) :
    MainStack permissions live (putTrue alloc.mem array (payload 2) (sp + 1984#64)) sp
      array 4 [(payload 2, [1])] := by
  obtain ⟨_, call, _⟩ := h.via
  have gap : DisjointRead array 24 (sp + 1984#64) 24 := h.apart (held (by decide))
  have buf : DisjointRead (payload 2) 1 (sp + 1984#64) 24 :=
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
  have same : withItems live [(payload 2, [1])] = withRegion live (payload 2) 1 := by
    funext x
    simp [withItems, withRegion]
  rw [same]
  exact slots

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
