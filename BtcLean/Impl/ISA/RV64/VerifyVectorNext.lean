import BtcLean.Impl.ISA.RV64.VerifyKeyHashNext
import BtcLean.Impl.ISA.RV64.VerifyVectorActive

/-!
  # Advancing the interpreter after a push

  Checked claims:
  * The linked loop reaches the next reader with the same vector storage.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable)

set_option maxRecDepth 65536

variable {r : Nat → Word}
variable {hash : List UInt8} {array : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s : State}
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (Items)
variable {items : Items} {position count : Nat} {cursor : Word} {op : UInt8} {tail : List UInt8}
variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Passing the size check and reaching a nonempty suffix advances
the opcode position by one without touching the byte cursor,
stack, reader or operation count. -/
theorem VectorActive.advance (state : VectorActive hash items array position count cursor s ctx)
    (pc : s.pc = coreRV64EvalScriptBase + 508) (size : hash.length = 20)
    (small : position < 10000)
    (view : Core.ScriptRange s.mem cursor (0x10000 + 25) (op :: tail)) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreRV64EvalScriptBase + 372 ∧
      t.mem = s.mem ∧ VectorActive hash items array (position + 1) count cursor t ctx := by
  obtain ⟨r, dst, obj, caller, ⟨top, gp, tp, stk, script, err⟩, ver, idx, active, last⟩ :=
    state.caller
  obtain ⟨mapped, ex⟩ := state.image.interpreter size
  obtain ⟨regs, path, pos, flag, keep⟩ :=
    Eval.Payload.advancePush (r := s.regs) (regs := s.regs) (suffix := op :: tail)
      mapped ex (by rw [top]; exact readable (by decide)) (by rw [top]; decide)
      (fun _ _ => rfl) active idx small
      (by rw [top]; exact state.control.2.2.2.1)
      (by rw [top, state.current, last]; exact view)
  rw [← pc] at path
  refine ⟨⟨coreRV64EvalScriptBase + 372, regs, s.mem⟩, path, rfl, rfl, state.image,
    state.control, (keep 21 (by decide)).trans state.baseVersion, ⟨r, dst, obj, caller,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, pos, flag, ?_⟩,
    state.current, state.vector, state.store⟩
  all_goals
    simp (disch := decide) only [keep, top, gp, tp, stk, script, err, ver, last]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
