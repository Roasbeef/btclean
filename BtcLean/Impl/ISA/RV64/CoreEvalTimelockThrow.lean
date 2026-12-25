import BtcLean.Impl.ISA.RV64.CoreEvalThrows
import BtcLean.Impl.ISA.RV64.CoreEvalTimelock

/-!
  # The timelock opcodes with a number that is too long on RV64

  Checked claims:
  * `timelockThrows`: OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY end
    the script with the status 1 if the top element has more than five
    bytes and the flag of the opcode is on.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (Opcode ScriptNum.read)
open CoreSpend

set_option maxRecDepth 65536

/-- The operand of a timelock opcode is too long. -/
theorem timelockThrows (c : Timelock) : StackThrows c.byte := by
  intro p H F lib S base start cell E table tx cache ctx d encode pair mine k old room data out cap
    rows next s u post throwing around at_ bad done
  have h := at_.stage
  have fixed := around.fixed
  have place : target c.byte = evalEntry + BitVec.ofNat 64 c.entry := by cases c <;> decide
  have site : EvalSite E (evalEntry + BitVec.ofNat 64 c.entry) u := place ▸ at_.site
  rw [c.execute_eq d ctx data next s around.lockTime around.sequence] at bad
  have flag : c.enabled E.flags = c.on d.flags := by
    rw [around.flagsArg, c.enabled_argument]
  have few := at_.few
  unfold Timelock.rule at bad
  cases on : c.on d.flags
  · simp [on] at bad
  simp only [on, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← at_.items] at bad
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · simp [stackItems] at bad
  rw [stackItems_snoc] at bad
  simp only [List.length_append, List.length_singleton] at few
  cases number : ScriptNum.read false 5 row.bytes with
  | none =>
    obtain ⟨t, path, pc, same, link, hold, -, -, x11, -, x13⟩ := timelockNumber
      (count := front.length) (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses)
      site.hold h.cells (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩) fixed.vecEven
      h.stack.first (by simpa using h.stack.last) (by omega) (flag.trans on)
    rw [← site.pc] at path
    exact .code path (Stage.numberThrow throwing around.services.helpers fixed (same.symm ▸ h)
      (by cases c <;> decide) pc link (i := front.length) (limit := 5) (by simp) x11 x13 hold
      (by simpa using number) done)
  | some v =>
    simp only [number] at bad
    split at bad
    · cases bad
    split at bad
    · cases bad
    split at bad <;> cases bad

/-- OP_CHECKLOCKTIMEVERIFY. -/
theorem checkLockTimeThrows : StackThrows 0xb1 := timelockThrows .lockTime

/-- OP_CHECKSEQUENCEVERIFY. -/
theorem checkSequenceThrows : StackThrows 0xb2 := timelockThrows .sequence

end BtcLean.Impl.ISA.RV64.CoreEval
