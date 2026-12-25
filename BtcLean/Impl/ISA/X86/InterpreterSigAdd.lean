import BtcLean.Impl.ISA.X86.InterpreterControl

/-!
  # The handler of OP_CHECKSIGADD outside tapscript on x86-64

  Core has a handler for the byte 0xba, but only tapscript gives this opcode
  a meaning. The handler first tests the signature version. For a legacy or a
  version-zero witness script it fails as for an unknown opcode.

  Checked claims:
  * `sigAddFailed`: the machine code stores the status 15 and goes to the
    common exit.
  * `sigAddRuns`: the handler has the result of the reference before
    tapscript.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (handle)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def testRaw := isa_region coreAMD64EvalScript 5483 13
private def failRaw := isa_region coreAMD64EvalScript 10725 44

private def testCode := testRaw.val
private def failCode := failRaw.val

private def testSlice : Slice := ⟨5483, testCode, _, by decide +kernel, testRaw.property⟩
private def failSlice : Slice := ⟨10725, failCode, _, by decide +kernel, failRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo version : Word}
  {r : Nat → Word} {f : Flags}

/-- OP_CHECKSIGADD fails for the versions BASE and WITNESS_V0. -/
theorem sigAddFailed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4)
    (versionAt : readLE m (sp + 168#64) 4 = version) (old : version = 0 ∨ version = 1) :
    CheckedArrives p ⟨evalEntry + 5483, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 15)) := by
  have null : (err == 0#64) = false := by simpa using some
  have whole := linked
  refine enterSlice testSlice testCode 0 whole rfl (by decide) fun code ex => ?_
  rcases old with rfl | rfl
  all_goals
    x86_steps 1 code ex room [top, frame, versionAt]
    refine enterSlice failSlice failCode 0 whole rfl (by decide) fun code ex => ?_
    x86_steps 3 code ex room [top, frame, errAt, first, last, null, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩

/-- OP_CHECKSIGADD fails outside tapscript, as an opcode without a meaning. -/
theorem sigAddRuns : EcdsaRuns 0 0xba := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine old around
    k data next s L u post at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  have bad : handle c 0xba data next s = .error .badOpcode := by
    rw [handle, ite_eq_left live]
    change Script.Interpreter.checkSigAdd c s = _
    rw [Script.Interpreter.checkSigAdd]
    exact ite_eq_left fun is => by
      rw [is] at old
      cases old
  rw [bad] at done
  have versionAt : readLE u.mem (E.sp + 168#64) 4 = E.version :=
    at_.between.stage.cells (168#64, 4, E.version) (by simp [EvalCall.cells, EvalCall.during])
  refine at_.fails (e := .badOpcode) around.fixed (by decide)
    (fun linked room top frame errAt first last some write =>
      sigAddFailed linked room top frame errAt first last some write versionAt ?_) done
  exact around.versions.imp_right fun other => other.resolve_right fun is => by
    rw [around.tap.mp is] at old
    cases old

end BtcLean.Impl.ISA.X86.Interpreter
