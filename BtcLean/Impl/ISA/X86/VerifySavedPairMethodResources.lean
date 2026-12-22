import BtcLean.Impl.ISA.X86.VerifySavedPairMethodExit
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerResources

/-!
  # The two live allocations and OP_CHECKSIG frame fields

  The original two-item prefix and reader are still separate.
  Both release calls use the original payload lengths. The
  caller's opcode and main stack slots retain their values.

  Checked claims:
  * Both payloads are owned in their actual release order.
  * The interpreter can reload the main vector and opcode.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {origin target result signed checked call builder fin back : State}

open Eval.InlineInsert
variable {ip prev invoke : State}

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
variable {finish ret : Word} {saved : Nat} {items : Items} {pop : State}

/-- The key, signature, reader and array are separate allocations
available for destruction in that order after helper success. -/
theorem MethodExit.resources
    (h : MethodExit flags hash signature key ptr address array origin target u done) :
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
theorem MethodExit.main
    (h : MethodExit flags hash signature key ptr address array origin target u done) :
    readLE done.mem (sp + 160#64) 8 = sp + 1984#64 := by
  obtain ⟨_, _, _, _, _, bound, keep, _⟩ := h.preserved
  rw [keep _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), bound.start.fields.main]

/-- The last handler's opcode field still contains OP_CHECKSIG
after the actual checker and helper returns. -/
theorem MethodExit.opcode
    (h : MethodExit flags hash signature key ptr address array origin target u done) :
    readLE done.mem (sp + 180#64) 4 = 172 := by
  obtain ⟨_, _, _, _, _, bound, keep, _⟩ := h.preserved
  obtain ⟨_, _, _, dispatch⟩ := bound.start.via
  obtain ⟨_, _, _, _, _, _, op, _⟩ := dispatch.read.via
  have gap : DisjointRead (sp + 100#64) 4 (sp + 180#64) 4 :=
    separate (by decide) (by decide) (by decide)
  rw [keep _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)),
    dispatch.mem, Eval.charge, gap.read_store, op]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
