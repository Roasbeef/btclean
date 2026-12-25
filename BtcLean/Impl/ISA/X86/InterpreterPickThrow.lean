import BtcLean.Impl.ISA.Spend.NumberCases
import BtcLean.Impl.ISA.X86.InterpreterPickOperand
import BtcLean.Impl.ISA.X86.InterpreterThrows

/-!
  # OP_PICK and OP_ROLL with a number that is too long on x86-64

  Checked claims:
  * `pickThrows`, `rollThrows`: both opcodes end the script with the status
    1 if the operand has more than four bytes.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Opcode)

set_option maxRecDepth 65536

/-- The operand of the common part is too long. -/
private theorem pickOrRollThrows {op : UInt8} {roll : Bool}
    (place : target op = evalEntry + BitVec.ofNat 64 3098)
    (same : ∀ c data next s, Script.Interpreter.execute c data next (Opcode.ofByte op) s =
      Script.Interpreter.pickOrRoll roll s) : StackThrows op := by
  intro p H F lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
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
    obtain ⟨pc, r, f, m, fsU⟩ := u
    obtain ⟨pcE, top, frame, script, tls, df⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, heap, keep, call, -, from_, -, one⟩ := pickEnter (f := f) (fs := fsU)
      body top frame (h.cells (67#64, 1, 0) (by simp [EvalCall.cells]))
    have h1 := (h.changes fixed keep (by decide) (by decide)).changes fixed (link_changes call)
      (by decide) (by decide)
    exact .code path (h1.numberThrow throwing around.services.helpers fixed (by decide) call
      (path.direction.trans df) (i := rest'.length + 1) (limit := 4) (by simp) from_ one
      (by simpa using read) frame script done)
  · simp only [ok, bind, Except.bind] at bad
    split at bad
    · cases bad
    · split at bad <;> cases bad

/-- OP_PICK. -/
theorem pickThrows : StackThrows 0x79 :=
  pickOrRollThrows (roll := false) (by decide) fun _ _ _ _ => rfl

/-- OP_ROLL. -/
theorem rollThrows : StackThrows 0x7a :=
  pickOrRollThrows (roll := true) (by decide) fun _ _ _ _ => rfl

end BtcLean.Impl.ISA.X86.Interpreter
