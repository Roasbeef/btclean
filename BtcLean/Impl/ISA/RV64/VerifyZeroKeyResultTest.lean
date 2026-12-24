import BtcLean.Impl.ISA.RV64.VerifyZeroKeyResultExit
import BtcLean.Impl.ISA.RV64.VerifyNullResultTest
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyUnwind

/-!
  # Testing the false item after RV64 CHECKSIG

  The verifier observes the null header from the interpreter's
  result stack, then reports the script evaluation failure.

  Checked claims:
  * The verifier enters its destructor with error two, retaining
    the saved bounds for both P2SH modes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s v z out : State} {hash right : List UInt8} {flags : Flags}
open BtcLean.Impl.ISA.EvalImages
variable {x : State} {empty : Bool}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (live readable)
open KeyHash (falseStack_header)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- When the verifier sees a false result, the only element has no payload. -/
theorem ZeroKeyResultExit.falseHeader
    (h : ZeroKeyResultExit flags hash right s v out empty) :
    Core.Output.Header out.mem (sp + 56) (headers 4) ((headers 4) + 24) ((headers 4) + 96) ∧
    Core.Output.Header out.mem (headers 4) 0 0 0 ∧
    Core.Heap.Fresh live permissions.readable permissions.writable 0 0 (headers 4) 96 := by
  obtain ⟨z, _, _, depth, _⟩ := h.path
  obtain ⟨head, slot⟩ := falseStack_header depth.start.active.store.header
  have frame : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have buffer : DisjointRead 0x4000 4 (headers 4) 24 := away (by decide)
  rw [h.mem, resultStack, ite_eq_right (by decide)]
  exact ⟨head.after fun i hi => (frame.field i 8 hi).read_store ..,
    slot.after fun i hi => (buffer.field i 8 hi).read_store ..,
    Eval.Payload.freshPrior depth.start.active.store.contents.2.2
      fun x old => .inl (moreLive x old)⟩

/-- A false signature leaves an empty vector. Core reaches the
destructor with error two and the original saved stack bounds. -/
theorem ZeroKeyResultExit.reject (h : ZeroKeyResultExit flags hash right s v out empty)
    (size : hash.length = 20) :
    CheckedArrives permissions out (fun t =>
      AtRelease flags 0 t ∧ t.mem = storeLE 4 out.mem 0x4000 2) := by
  obtain ⟨head, item, slots⟩ := h.falseHeader
  obtain ⟨env, truth, test, current⟩ := h.caller.verifier h.restore h.image size
  have tail : readLE out.mem (sp + 64) 8 = headers 4 + 24 := head.2.1
  have zero : Core.ScriptRange out.mem 0 0 [] := ⟨rfl, by decide, by simp⟩
  have safe : Span permissions.readable 0 ([] : List UInt8).length := readable (by decide)
  have first : DataAccess permissions.readable (headers 4) 8 :=
    ⟨by decide, by simpa using slots.1.2.1.field 0 8 (by decide)⟩
  have second : DataAccess permissions.readable (headers 4 + 8) 8 :=
    ⟨by decide, slots.1.2.1.field 8 8 (by decide)⟩
  obtain ⟨a, steps, loc, mem, args, _⟩ :=
    Verify.topItem truth (readable (by decide)) (by decide) current h.success
      head.1 tail (by decide) first second item.1 item.2.1 zero safe test
  rw [← h.pc] at steps
  change a.pc = coreRV64VerifyScriptBase + 362 at loc
  obtain ⟨first, last, cap⟩ := h.caller.copy.bounds
  obtain ⟨start, path, dest, ready, written⟩ :=
    Verify.rejectItemWith env.code.1 env.frame.1 (by decide) args first last cap
      (fun nz => (resultSlot flags nz).1) env.code.2.1
  rw [← loc, ← mem] at path
  exact ⟨start, steps.trans path, ⟨dest, ready⟩, written⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
