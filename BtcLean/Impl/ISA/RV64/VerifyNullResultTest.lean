import BtcLean.Impl.ISA.RV64.VerifyBackupResultTest
import BtcLean.Impl.ISA.RV64.VerifyNullResultView
import BtcLean.Impl.ISA.RV64.VerifyNullUnwind

/-!
  # Rejecting the single empty stack item

  Checked claims:
  * The verifier tests the false item and publishes error two before any witness test.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t v out : State} {hash right : List UInt8} {flags : Flags} {a q first : State}
open BtcLean.Impl.ISA.EvalImages
variable {empty : Bool}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (readable)
open VerifySequenceFixture (live imageIndex)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On either Boolean result the original caller can check the top
item and later execute the linked stack destructor. -/
theorem NullResultExit.verifier (h : NullResultExit flags hash right s v out empty)
    (size : hash.length = 20) :
    Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee (registers flags) out.mem ∧
    Text.Mapped coreRV64VerifyScriptBase truthCode out.mem ∧
    TextAccess permissions coreRV64VerifyScriptBase truthCode.size ∧
    Live (registers flags) sp 0x6028 out.regs := by
  have aligned : registers flags 1 &&& ~~~1 = registers flags 1 := by
    change VerifySequenceFixture.regs 1 &&& ~~~1 = VerifySequenceFixture.regs 1
    decide
  exact KeyHash.verifierFrom (q := registers flags)
    ⟨s, h.caller.call, rfl⟩ ⟨rfl, aligned⟩ h.caller.outer h.caller.key h.restore h.image size
    (h.image.mapped size (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel))

/-- A false signature leaves an empty vector. Core reaches the
destructor with error two and the original saved stack bounds. -/
theorem NullResultExit.reject (h : NullResultExit flags hash right s v out empty)
    (size : hash.length = 20) :
    CheckedArrives permissions out (fun t =>
      AtRelease flags 0 t ∧ t.mem = storeLE 4 out.mem 0x4000 2) := by
  obtain ⟨head, item, slots⟩ := h.falseHeader
  obtain ⟨env, truth, test, current⟩ := h.verifier size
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
