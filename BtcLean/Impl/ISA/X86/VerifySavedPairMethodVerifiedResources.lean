import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedExit
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodResources

/-!
  # The resources retained after real verification

  Recover the stack resources and released comparison byte from the
  same matching invocation, independent of the signature result.

  Checked claims:
  * The two operands are separate from the reader and array.
  * The saved stack field and opcode are available in the interpreter.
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

/-- The key, signature, reader and array are separate allocations
available for destruction in that order after helper success. -/
theorem VerifiedExit.resources
    (h : VerifiedExit flags hash signature key ptr address array origin target u z done ok) :
    DataAllocation (releaseLive array [(ptr, signature)]) permissions address key.length ∧
    DataAllocation (releaseLive array []) permissions ptr signature.length ∧
    DataAllocation (withRegion live array 96) permissions (reader 20) 20 ∧
    DataAllocation live permissions array 96 := by
  obtain ⟨_, _, _, _, _, bound, _, _⟩ := h.preserved
  obtain ⟨_, _, _, atSig⟩ := bound.start.via
  have space := atSig.read.space
  rw [← h.slots] at space
  obtain ⟨both, slots, _⟩ :=
    h.stack.storage.2.1.withReader h.stack.storage.2.2 space
  have full := both.extended slots
  have disj := full.head.2.apart (full.tail.span List.mem_cons_self)
  have last := Core.StackItems.extendFresh full.tail.head.2 disj
  refine ⟨?_, ?_, Core.StackItems.restrictFresh space ?_,
    Core.StackItems.restrictFresh h.stack.storage.2.2 (fun _ a => .inl a)⟩
  · unfold releaseLive
    rw [← Core.StackItems.withItems_region,
      show [(ptr, signature)] = [] ++ [(ptr, signature)] from rfl,
      Core.StackItems.withItems_append]
    exact last
  · unfold releaseLive
    rw [← Core.StackItems.withItems_region, Core.StackItems.withItems_nil]
    exact Core.StackItems.restrictFresh full.head.2 fun _ a => .inl a
  · intro x hx
    rcases hx with a | b
    · exact .inl (.inl a)
    exact .inr b

/-- The saved main stack address still names the interpreter stack
after the transaction checker and the helper's normal return. -/
theorem VerifiedExit.main
    (h : VerifiedExit flags hash signature key ptr address array origin target u z done ok) :
    readLE done.mem (sp + 160#64) 8 = sp + 1984#64 := by
  obtain ⟨_, _, _, _, _, bound, keep, _⟩ := h.preserved
  rw [keep.read _ _ (held (by decide)) (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), bound.start.fields.main]

/-- The last handler's opcode field still contains OP_CHECKSIG
after the actual checker and helper returns. -/
theorem VerifiedExit.opcode
    (h : VerifiedExit flags hash signature key ptr address array origin target u z done ok) :
    readLE done.mem (sp + 180#64) 4 = 172 := by
  obtain ⟨_, _, _, _, _, bound, keep, _⟩ := h.preserved
  obtain ⟨_, _, _, dispatch⟩ := bound.start.via
  obtain ⟨_, _, _, _, _, _, op, _⟩ := dispatch.read.via
  have gap : DisjointRead (sp + 100#64) 4 (sp + 180#64) 4 :=
    separate (by decide) (by decide) (by decide)
  rw [keep.read _ _ (held (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)),
    dispatch.mem, Eval.charge, gap.read_store, op]

/-- The matching comparison freed the byte before the signature
helper ran, so it is available for the result allocation. -/
theorem VerifiedExit.resultSpace
    (h : VerifiedExit flags hash signature key ptr address array origin target u z done ok) :
    DataAllocation (releaseLive array [(ptr, signature), (address, key)])
      permissions (Core.SequencePool.payload 2) 1 := by
  obtain ⟨_, _, _, _, pass, _⟩ := h.preserved
  obtain ⟨_, freed, _⟩ := pass.via
  rw [h.slots]
  exact freed.fresh

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
