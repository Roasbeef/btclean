import BtcLean.Impl.ISA.X86.InterpreterThrows
import BtcLean.Impl.ISA.X86.InterpreterTimelock

/-!
  # The timelock opcodes with a number that is too long on x86-64

  Checked claims:
  * `timelockThrows`: OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY end
    the script with the status 1 if the top element has more than five
    bytes and the flag of the opcode is on.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Opcode ScriptNum.read)

set_option maxRecDepth 65536

/-- The operand of a timelock opcode is too long. -/
theorem timelockThrows (c : Timelock) : StackThrows c.byte := by
  intro p H F lib S base start fs E table tx cache ctx d encode pair mine k old room data out cap
    rows next s u post throwing around at_ bad done
  have h := at_.stage
  have fixed := around.fixed
  have place : target c.byte = evalEntry + BitVec.ofNat 64 c.entry := by cases c <;> decide
  have site : EvalSite fs E (evalEntry + BitVec.ofNat 64 c.entry) u := place ▸ at_.site
  rw [c.execute_eq d ctx data next s around.lockTime around.sequence] at bad
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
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
    obtain ⟨-, t, path, call, -, from_, -, one⟩ := site.arrives
      (timelockNumber (count := front.length) (fixed.linked.work fixed.ses h.work)
        (fixed.frame.room fixed.ses (by decide)) site.top site.frame
        (cell 160#64 8 E.vec (by simp [EvalCall.cells])) readVec h.stack.first
        (by simpa using h.stack.last) (by omega) (cell 104#64 4 E.flags (by simp [EvalCall.cells]))
        (flag.trans on) (cell 67#64 1 0 (by simp [EvalCall.cells])))
    exact .code path ((h.changes fixed (link_changes call) (by decide) (by decide)).numberThrow
      throwing around.services.helpers fixed (by cases c <;> decide) call
      (path.direction.trans site.direction) (i := front.length) (limit := 5) (by simp) from_ one
      (by simpa using number) (by simpa [put_apply] using site.frame)
      (by simpa [put_apply] using site.script) done)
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

end BtcLean.Impl.ISA.X86.Interpreter
