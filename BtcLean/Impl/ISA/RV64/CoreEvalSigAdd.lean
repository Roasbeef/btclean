import BtcLean.Impl.ISA.RV64.CoreEvalControl

/-!
  # The handler of OP_CHECKSIGADD outside tapscript on RV64

  Core has a handler for the byte 0xba, but only tapscript gives this opcode
  a meaning. The handler first tests the signature version. For a legacy or a
  version-zero witness script it fails as for an unknown opcode.

  Checked claims:
  * `sigAddFailed`: the machine code stores the status 15 and goes to the
    common exit.
  * `sigAddRuns`: the handler has the result of the reference.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (handle)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def testRaw := isa_region coreRV64EvalScript 2572 10
private def failRaw := isa_region coreRV64EvalScript 13822 20

private def testCode := testRaw.val
private def failCode := failRaw.val

private def testSlice : Slice := ⟨2572, testCode, by decide +kernel, _, by decide +kernel,
  testRaw.property⟩
private def failSlice : Slice := ⟨13822, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo : Word} {r : Nat → Word}

/-- OP_CHECKSIGADD fails for the versions BASE and WITNESS_V0. -/
theorem sigAddFailed (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (errAt : r 19 = err) (first : readLE m (sp + 336#64) 8 = altLo)
    (last : readLE m (sp + 344#64) 8 = altHi) (some : err ≠ 0)
    (write : DataAccess p.writable err 4) (old : r 22 = 0 ∨ r 22 = 1) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 2572, r, m⟩
      (FailedAt r altHi altLo (storeLE 4 m err (word 15))) := by
  have null : (err == 0#64) = false := by simpa using some
  have test : ¬1 < (r 22).toNat := by rcases old with eq | eq <;> rw [eq] <;> decide
  refine enterSlice testSlice testCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [test, decide_false, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room []
  refine enterSlice failSlice failCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, first, last, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- OP_CHECKSIGADD fails outside tapscript, as an opcode without a meaning. -/
theorem sigAddRuns : OpcodeRuns 0 0xba := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ _ done
  have live : s.conditions.all id = true := at_.reached.resolve_right (by decide)
  have ecdsa := around.spend.ecdsa
  have bad : handle c 0xba data next s = .error .badOpcode := by
    rw [handle, ite_eq_left live]
    change Script.Interpreter.checkSigAdd c s = _
    rw [Script.Interpreter.checkSigAdd]
    rcases ecdsa with eq | eq <;> simp [eq]
  rw [bad] at done
  have fixed := around.fixed
  have h := at_.between
  have cell (o : Word) (w : Word) (mem : (o, 8, w) ∈ (E.during s L).cells) :
      readLE u.mem (E.sp + o) 8 = w := h.stage.cells _ mem
  have alt := cell 336#64 L.altOut (by simp [EvalCall.cells, EvalCall.during])
  have altEnd := cell 344#64 (L.altOut + word (24 * L.altRows.length))
    (by simp [EvalCall.cells, EvalCall.during])
  have site := at_.site
  rw [show target 0xba = evalEntry + BitVec.ofNat 64 2572 by decide] at site
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have regs := hold.all
  have version : r 22 = 0 ∨ r 22 = 1 := by
    rw [show r 22 = E.version from regs.2.2.2.2.2.2.2.1, around.spend.versionArg, versionWord]
    split
    · exact .inl rfl
    · exact .inr rfl
  have write : DataAccess p.writable E.err 4 := err_write fixed
  obtain ⟨v, path, failed⟩ := sigAddFailed (fixed.linked.work fixed.ses h.stage.work)
    (fixed.frame.room fixed.ses) regs.1 regs.2.2.2.2.2.1 alt altEnd fixed.errSome
    write version
  exact .code path (Between.failed fixed h done hold failed)

end BtcLean.Impl.ISA.RV64.CoreEval
