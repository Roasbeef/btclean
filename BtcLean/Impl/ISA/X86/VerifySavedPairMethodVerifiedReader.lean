import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedItem
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodReader

/-!
  # Releasing the reader after a Boolean result

  Keep both candidate payloads and the conditional backup live in
  the final reader deletion, using one interval for each allocation.

  Checked claims:
  * The checked call releases the original twenty-byte reader.
  * The reader is disjoint from the surviving allocations.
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

/-- Caller memory, saved pair, main vector and the possibly occupied
one-byte payload are all protected during the reader release. -/
def resultRegion (array : Word) : Word → Prop :=
  withRegion (withRegion reserved array 96) (poolPayload 2) 1

/-- The twenty-byte reader allocation misses both the conditional
backup and the one-byte payload of a true result. -/
theorem VerifiedExit.readerSpace
    (h : VerifiedExit flags hash signature key ptr address array origin target u z done ok) :
    DataAllocation (resultRegion array) permissions (reader 20) 20 := by
  have space := h.resources.2.2.1
  have wider : DataAllocation (withRegion (withRegion live array 96) vector 4096)
      permissions (reader 20) 20 :=
    Core.StackItems.extendFresh space (separate (by decide) (by decide) (by decide))
  apply Core.StackItems.extendFresh _ (separate (by decide) (by decide) (by decide))
  apply Core.StackItems.restrictFresh wider
  intro x hx
  rcases hx with (hx | hx) | hx
  · exact .inl (.inl hx)
  · exact .inr hx
  exact .inl (.inr hx)

/-- The final increment and report lead to the real deletion
of all twenty bytes reserved for the empty script reader. -/
theorem VerifiedItem.freeReader
    (h : VerifiedItem flags hash signature key ptr address array origin target u z done next ok)
    (size : hash.length = 20) :
    ∃ back, Eval.Payload.ViaDelete permissions (resultRegion array) respond
        coreAMD64EvalScriptBase sp (reader 20) 20 next back ∧
      back.pc = coreAMD64EvalScriptBase + 1438 ∧ back.fsBase = 0x6000 ∧
      back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧ back.regs 14 = 1 ∧
      Core.Heap.Preserved (resultRegion array) (sp - 8) 8
        (Eval.reportSuccess (Eval.increment next.mem sp) (registers 9)) back.mem := by
  obtain ⟨image, del⟩ := h.source.inputCode size
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have access : UserSpan permissions.readable sp 1848 := readable (by decide)
  have ctl := h.control
  have run := Eval.reportBalanced (f := next.flags) (fs := 0x6000) image ex access
    (writable (by decide) (by decide)) ctl.fields.status ctl.one ctl.buffer.1
    ctl.fields.alt.1 ctl.fields.alt.2
    (fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩)
    h.regs.1 h.regs.2.1 (ctl.iter.trans ctl.fields.last.symm) ctl.balanced
  have start : (⟨coreAMD64EvalScriptBase + 723, next.regs, next.flags,
      next.mem, 0x6000⟩ : State) = next := by rw [← h.pc, ← h.tls]
  rw [start] at run
  obtain ⟨_, t, path, cleanup⟩ := run
  have cap := ctl.buffer.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at cap
  have limit : readLE (Eval.reportSuccess (Eval.increment next.mem sp) (registers 9))
      (sp + 304#64) 8 = reader 20 + word 20 :=
    (Eval.final_read (separate (by decide) (by decide) (by decide))
      (fun _ => separate (by decide) (by decide) (by decide))).trans cap
  exact Eval.Payload.release (low := low) image ex del
    (executable (by decide) (by decide +kernel)) access rfl (by decide)
    (readable (by decide)) (writable (by decide) (by decide))
    path cleanup (by decide) limit (readerRelease _ _)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
