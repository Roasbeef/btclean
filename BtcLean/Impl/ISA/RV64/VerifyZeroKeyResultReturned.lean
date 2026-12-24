import BtcLean.Impl.ISA.RV64.VerifyZeroKeyResultTest
import BtcLean.Impl.ISA.RV64.VerifyNullResultReturned

/-!
  # The RV64 VerifyScript return after a false empty-key check

  With the last item false, the verifier reports error two before
  cleaning up both stacks. Only the saved signature can still have
  a payload allocation.

  Checked claims:
  * The verifier restores its caller, returns zero and leaves error
    two in the original status slot after all releases.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s v w out result : State} {hash right : List UInt8} {flags : Flags}
open BtcLean.Impl.ISA.EvalImages
variable {empty : Bool}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (live kept)
variable {code : Word}

/-- With a single false item on the stack, Core unwinds the
saved pair first, then the main stack and finally the calling frame. -/
def ZeroKeyResultReturned (flags : Flags) (right : List UInt8) (out result : State) : Prop :=
  ∃ start main back,
    CheckedTrace permissions out start ∧ start.pc = coreRV64VerifyScriptBase + 380 ∧
    DropSavedZeroKey flags right start main ∧
    StackDeleted permissions live zeroKeyReply coreRV64VerifyScriptBase sp (headers 4) 4
      [] main back ∧
    Returns permissions back (· = result) ∧
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
    result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 2 ∧
    Tokenizer.Keeps live main.mem result.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A false signature returns failure with error two. The verifier
releases the optional pair and the original four-slot array. -/
theorem ZeroKeyResultExit.finishFalse
    (h : ZeroKeyResultExit flags hash right s v out empty)
    (size : hash.length = 20) (bound : right.length ≤ 520) :
    ∃ result, ZeroKeyResultReturned flags right out result := by
  obtain ⟨start, trace, entry, mem⟩ := h.reject size
  have env := (h.caller.verifier h.restore h.image size).1.reported (code := 2) (resultSlot flags)
  change Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
    (registers flags) (storeLE 4 out.mem 0x4000 2) at env
  have copy := (h.caller.status bound 2).copy
  rw [← mem] at env copy
  obtain ⟨main, saved, pc, leave, same⟩ := entry.dropZeroKey copy env
  rw [← same] at env
  have written := same.trans mem
  obtain ⟨stack, item, slots⟩ := h.falseHeader
  have head : Core.Output.Header main.mem (sp + 56) (headers 4) (headers 4 + 24)
      (headers 4 + 96) := by
    have gap : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
    rw [written]
    exact stack.after fun i hi => (gap.field i 8 hi).read_store ..
  have zero : readLE main.mem (headers 4) 8 = 0 := by
    have gap : DisjointRead 0x4000 4 (headers 4) 8 := away (by decide)
    rw [written, gap.read_store]
    exact item.1
  obtain ⟨back, drop, before, w, steps, ret, last, link, restore, answer, keptMem⟩ :=
    finishNullFalse env pc leave head zero slots
  obtain ⟨call, request, response, resumes⟩ := drop
  have pcDelete := request.2.1.1
  have reply := zeroKeyReply_of_pc (s := call) (by rw [pcDelete]; decide) response
  refine ⟨w, start, main, back, trace, entry.1, saved, ⟨call, request, reply, resumes⟩,
    ⟨before, w, steps, ret, last, rfl⟩, link, restore, answer, ?_, keptMem⟩
  rw [keptMem.read (show Span live 0x4000 4 from kept (by decide)), written, readLE_store32]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
