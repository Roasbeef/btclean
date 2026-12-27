import BtcLean.Impl.ISA.RV64.CoreEvalPickOperand
import BtcLean.Impl.ISA.RV64.CoreEvalThrows
import BtcLean.Impl.ISA.Spend.NumberCases

/-!
  # OP_PICK and OP_ROLL with a number that is too long on RV64

  Checked claims:
  * `pickThrows`, `rollThrows`: both opcodes end the script with the status
    1 if the operand has more than four bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode)
open CoreSpend

set_option maxRecDepth 65536

/-- The operand of the common part is too long. -/
private theorem pickOrRollThrows {op : UInt8} {roll : Bool}
    (place : target op = evalEntry + BitVec.ofNat 64 2350)
    (same : ∀ c data next s, Script.Interpreter.execute c data next (Opcode.ofByte op) s =
      Script.Interpreter.pickOrRoll roll s) : StackThrows op := by
  intro p H F lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post throwing around at_ bad done
  have fixed := around.fixed
  have h := at_.stage
  have few := at_.few
  have site := at_.site
  rw [place] at site
  rw [same] at bad
  unfold Script.Interpreter.pickOrRoll at bad
  rw [← at_.items] at bad
  rcases List.eq_nil_or_concat' rows with rfl | ⟨rest, operand, rfl⟩
  · simp [stackItems] at bad
  rcases List.eq_nil_or_concat' rest with rfl | ⟨rest', under, rfl⟩
  · simp [stackItems] at bad
  have size : (rest' ++ [under] ++ [operand]).length = rest'.length + 2 := by simp
  have items : stackItems (rest' ++ [under] ++ [operand]) =
      operand.bytes :: under.bytes :: stackItems rest' := by simp [stackItems]
  rw [items] at bad
  rcases Spend.readNumber_cases operand.bytes with ⟨read, -⟩ | ⟨v, -, ok⟩
  · have body := h.body fixed
    rw [size] at body
    obtain ⟨pc, r, m⟩ := u
    obtain ⟨pcE, hold⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨t, path, memT, holdT, pcT, link, -, a1, -, a3⟩ := pickEnter body hold
      (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
    rw [← memT] at h
    exact .code path (h.numberThrow throwing around.services.helpers fixed (by decide) pcT link
      (i := rest'.length + 1) (limit := 4) (by simp) a1 a3 holdT (by simpa using read) done)
  · simp only [ok, bind, Except.bind] at bad
    split at bad
    · cases bad
    · split at bad <;> cases bad

/-- OP_PICK. -/
theorem pickThrows : StackThrows 0x79 :=
  pickOrRollThrows (roll := false) (by decide +kernel) fun _ _ _ _ => rfl

/-- OP_ROLL. -/
theorem rollThrows : StackThrows 0x7a :=
  pickOrRollThrows (roll := true) (by decide +kernel) fun _ _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.CoreEval
