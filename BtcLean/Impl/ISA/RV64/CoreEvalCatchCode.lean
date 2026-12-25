import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreEvalClassify
import BtcLean.Impl.ISA.RV64.CoreEvalSite
import BtcLean.Impl.ISA.RV64.CoreEvalSlice
import BtcLean.Impl.ISA.RV64.CoreThrowService
import BtcLean.Impl.ISA.RV64.CoreWalk

/-!
  # The catch block of EvalScript on RV64

  EvalScript wraps its loop in `try` and `catch (...)`. The handler sets the
  status SCRIPT_ERR_UNKNOWN_ERROR, which has the number 1, and returns
  false.

  Checked claims:
  * The block starts the handler with the header of the exception.
  * It writes the status and ends the handler.
  * It goes to the common exit with the result zero.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp err altLo altHi : Word} {r : Nat → Word}

private def landingRaw := isa_region coreRV64EvalScript 16880 4
private def landingCode := landingRaw.val
private def landingPart : Slice :=
  ⟨16880, landingCode, by decide, _, by decide +kernel, landingRaw.property⟩

private def catchRaw := isa_region coreRV64EvalScript 16144 40
private def catchCode := catchRaw.val
private def catchPart : Slice :=
  ⟨16144, catchCode, by decide, _, by decide +kernel, catchRaw.property⟩

/-- The exception is caught. -/
theorem catchEnter (linked : Linked p m) : CheckedArrives p ⟨evalEntry + 16880, r, m⟩ (fun t =>
    t.pc = ThrowService.begin.base ∧ t.regs 1 = evalEntry + 16154 ∧ t.mem = m ∧
    t.regs 10 = r 10 ∧ ∀ j ∈ evalKept, t.regs j = r j) := by
  refine enterSlice landingPart landingCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex code []
  refine enterSlice catchPart catchCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex code []
  exact ⟨_, .refl, by dsimp only [ThrowService.base]; decide,
    show catchPart.base + 10#64 = _ by decide, rfl, rfl,
    by simp [evalKept, put_apply]⟩

/-- The status is written. -/
theorem catchStatus (linked : Linked p m) (errAt : r 19 = err) (some : err ≠ 0)
    (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 16154, r, m⟩ (fun t =>
      t.pc = ThrowService.finish.base ∧ t.regs 1 = evalEntry + 16166 ∧
      Changes [(err, 4)] m t.mem ∧ readLE t.mem err 4 = 1 ∧
      ∀ j ∈ evalKept, t.regs j = r j) := by
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice catchPart catchCode 10 linked rfl (by decide) fun code ex => ?_
  rv_steps 4 code ex code [errAt, null, bne]
  exact ⟨_, .refl, by dsimp only [ThrowService.base]; decide,
    show catchPart.base + 22#64 = _ by decide,
    storeLE_changes, (X86.StackReads.four _ _ _).trans (by decide),
    by simp [evalKept, put_apply]⟩

/-- The registers for the common exit are set. -/
theorem catchLeave (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 16166, r, m⟩ (FailedAt r altHi altLo m) := by
  refine enterSlice catchPart catchCode 22 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, first, last]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
