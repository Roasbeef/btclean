import BtcLean.Impl.ISA.RV64.VerifyBackupResultTest
import BtcLean.Impl.ISA.RV64.VerifyNullItem
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseReturn

/-!
  # Returning a false CHECKSIG result on RV64

  Checked claims:
  * The first verifier return restores the caller's saved registers.
  * An empty payload selects verdict zero and status two under either P2SH setting.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (signatureBuffer)
variable {x y p final : State} {ok empty : Bool}

open Core.SequencePool (headers payload reader)
open KeyHash (trueStack falseStack AtResult ImageAt OperandsReleased TrueDepth)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (readable)

open Core.StackItems (withRegion withItems Owned restrictFresh)
open VerifySequenceFixture (live imageIndex kept releases)
open VerifySequencePool (respond)
variable {code verdict : Word}

/-- The CHECKSIG Boolean selects the owned payloads. Core unwinds the
saved pair first, then the main stack and finally the calling frame. -/
def ResultReturned (flags : Flags) (left right : List UInt8) (ok : Bool)
    (verdict code : Word) (out result : State) : Prop :=
  ∃ start main back,
    CheckedTrace permissions out start ∧ start.pc = coreRV64VerifyScriptBase + 380 ∧
    DropSaved flags left right start main ∧
    StackDeleted permissions live respond coreRV64VerifyScriptBase sp (headers 4) 4
      (if ok then [(payload 2, [1])] else []) main back ∧
    Returns permissions back (· = result) ∧
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
    result.regs 10 = verdict ∧ (readLE result.mem 0x4000 4).truncate 32 = code.truncate 32 ∧
    Tokenizer.Keeps live main.mem result.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A false signature returns failure with error two. The verifier
releases the optional pair and the original four-slot array. -/
theorem ResultExit.finishFalse
    (h : ResultExit flags hash left right ptr address s v out empty false)
    (size : hash.length = 20) (small : left.length ≤ 520) (bound : right.length ≤ 520) :
    ∃ result, ResultReturned flags left right false 0 2 out result := by
  obtain ⟨start, trace, entry, mem⟩ := h.reject size
  have env := (h.verifier size).1.reported (code := 2) (resultSlot flags)
  change Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
    (registers flags) (storeLE 4 out.mem 0x4000 2) at env
  have copy := (h.caller.status small bound 2).copy
  rw [← mem] at env copy
  obtain ⟨main, saved, pc, leave, same⟩ := entry.drop copy env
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
  have first : DataAccess permissions.readable (headers 4) 8 :=
    ⟨by decide, by simpa using slots.1.2.1.field 0 8 (by decide)⟩
  obtain ⟨back, drop, before, w, steps, ret, last, link, restore, answer, keptMem⟩ :=
    Verify.finishNullItemFrom (capacity := 4) (array := headers 4) (response := respond)
      env pc leave head first zero slots (releases _ _ _ _)
  refine ⟨w, start, main, back, trace, entry.1, saved, drop,
    ⟨before, w, steps, ret, last, rfl⟩, link, restore, answer, ?_, keptMem⟩
  rw [keptMem.read (show Span live 0x4000 4 from kept (by decide)), written, readLE_store32]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
