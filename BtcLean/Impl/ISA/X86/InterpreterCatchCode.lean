import BtcLean.Impl.ISA.X86.CallingSlot
import BtcLean.Impl.ISA.X86.InterpreterHashCode
import BtcLean.Impl.ISA.X86.InterpreterSlice
import BtcLean.Impl.ISA.X86.ThrowCode
import BtcLean.Impl.ISA.X86.ThrowService
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The catch block of EvalScript on x86-64

  EvalScript wraps its loop in `try` and `catch (...)`. The handler sets the
  status SCRIPT_ERR_UNKNOWN_ERROR, which has the number 1, and returns
  false. The compiler put it into the cold part of the function.

  Checked claims:
  * The block starts the handler with the header of the exception.
  * It writes the status and ends the handler.
  * It goes to the common exit with the result zero.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err altLo altHi : Word} {r : Nat → Word} {f : Flags}

private def landingRaw := isa_region coreAMD64EvalScript 23547 9
private def landingCode := landingRaw.val
private def landingPart : Slice :=
  ⟨23547, landingCode, _, by decide +kernel, landingRaw.property⟩

/-- The exception is caught. -/
theorem catchEnter (linked : Linked p m) (code : ThrowLinked p m)
    (_room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) :
    CheckedArrives p ⟨evalEntry + 23547, r, f, m, fs⟩ (fun t =>
      (∃ heap, Calling sp fs t.regs heap ThrowService.begin.base (coreAMD64EvalColdBase + 77) t) ∧
      t.regs 7 = r 0 ∧ Changes (spots sp [(18446744073709551608#64, 8)]) m t.mem ∧
      t.regs 5 = r 5 ∧ t.regs 12 = r 12) := by
  refine enterSlice landingPart landingCode 0 linked rfl (by decide) fun here ex => ?_
  x86_steps 1 here ex _room [top]
  have linked := (code .cold).1
  have ex := (code .cold).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  rw [show landingPart.base + 18446744073702265500#64 = coreAMD64EvalColdBase + 118 by decide]
  x86_steps 2 linked ex _room [top]
  exact ⟨by dsimp only; decide, _, .refl, ⟨_, .at_top (by
    dsimp only [ThrowService.base]; decide) rfl rfl rfl⟩, by simp [put_apply], by spot_changes,
    by simp [put_apply], by simp [put_apply]⟩

/-- The status is written. -/
theorem catchStatus (code : ThrowLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (errAt : readLE m (sp + 152#64) 8 = err)
    (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨coreAMD64EvalColdBase + 77, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes [(err, 4)] m heap ∧ readLE heap err 4 = 1 ∧
      Calling sp fs t.regs heap ThrowService.finish.base (coreAMD64EvalColdBase + 92) t ∧
      t.regs 5 = r 5 ∧ t.regs 12 = r 12) := by
  have linked := (code .cold).1
  have ex := (code .cold).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  have null : (err == 0#64) = false := by simpa using some
  x86_steps 3 linked ex room [top, frame, errAt, null, Bool.not_false, ↓reduceIte]
  x86_steps 1 linked ex room [top]
  exact ⟨by dsimp only; decide, _, .refl, _, storeLE_changes,
    (StackReads.four _ _ _).trans (by decide), .at_top (by
      dsimp only [ThrowService.base]; decide) rfl rfl rfl, frame, rfl⟩

/-- The registers for the common exit are set. -/
theorem catchLeave (code : ThrowLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨coreAMD64EvalColdBase + 92, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 1344 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧
      (t.regs 14).truncate 8 = 0#8) := by
  have linked := (code .cold).1
  have ex := (code .cold).2
  simp only [ThrowCode.base, ThrowCode.image] at linked ex
  x86_steps 1 linked ex room [top, frame, first, last]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, top, frame, rfl, rfl,
    rfl, by simp [put_apply]⟩

end BtcLean.Impl.ISA.X86.Interpreter
