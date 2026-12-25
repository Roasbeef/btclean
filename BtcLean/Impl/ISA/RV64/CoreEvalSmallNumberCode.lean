import BtcLean.Impl.ISA.RV64.CoreEvalNumberPush
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The code of OP_1NEGATE and OP_1 to OP_16 on RV64

  One handler serves all these opcodes. The number is the opcode minus 80.

  Checked claims:
  * The handler passes this number to CScriptNum::serialize, and the vector
    at stack offset 360 to the function that moves it onto the stack.
  * Then it finds no block to release.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def smallRaw := isa_region coreRV64EvalScript 1420 26

private def smallCode := smallRaw.val

private def smallSlice : Slice := ⟨1420, smallCode, by decide +kernel, _, by decide +kernel,
  smallRaw.property⟩

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {E : EvalCall} {op : UInt8}

/-- After a call with result `x` in the frame the handler passes the vector
on. -/
private theorem smallPush (room' : Room p 65776 1744 0 E.sp) (hold : EvalHold E g)
    (slot : g 8 = E.sp + 360#64) :
    PushCode p E 360#64 g (evalEntry + 1432) (evalEntry + 1440) (evalEntry + 460)
      (EvalHold E) := by
  intro w site linked
  have hold := hold.back site
  have at_ := (site.kept 8 (by decide)).trans slot
  obtain ⟨pcW, r, m⟩ := w
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice smallSlice smallCode 12 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [at_, hold.all.2.2.2.1]
  refine ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, top, fun _ _ => rfl⟩,
    rfl, rfl, ?_⟩
  intro x site linked null
  have hold' : EvalHold E x.regs := (hold.keep (by simp [evalKept, put_apply])).back site
  obtain ⟨pcX, r', m'⟩ := x
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice smallSlice smallCode 20 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [top, null, beq_self_eq_true]
  exact ⟨_, .refl, by dsimp only; decide, hold'.keep (by simp [evalKept, put_apply]), rfl⟩

/-- The handler subtracts 80 with 32-bit arithmetic. -/
private theorem smallValue : ∀ n < 97, 0x4f ≤ n →
    BitVec.signExtend 64 (BitVec.truncate 32 (word n + 18446744073709551536#64)) =
      BitVec.ofInt 64 ((n : Int) - 80) := by
  decide

/-- The first call gets the number. -/
theorem smallEnter (low : 0x4f ≤ op.toNat) (high : op.toNat ≤ 0x60) (linked : Linked p m)
    (room' : Room p 65776 1744 0 E.sp) (hold : EvalHold E r) (code_ : r 12 = word op.toNat) :
    CheckedArrives p ⟨evalEntry + 1420, r, m⟩ (fun t => ∃ g,
      Calling E.sp g m coreRV64ScriptNumBase (evalEntry + 1432) t ∧
      t.regs 10 = E.sp + 360#64 ∧ t.regs 11 = BitVec.ofInt 64 ((op.toNat : Int) - 80) ∧
      PushCode p E 360#64 g (evalEntry + 1432) (evalEntry + 1440) (evalEntry + 460)
        (EvalHold E)) := by
  refine enterSlice smallSlice smallCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [hold.all.1, code_]
  refine ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, hold.all.1, fun _ _ => rfl⟩, rfl,
    smallValue op.toNat (by omega) low, smallPush room' (hold.keep (by simp [evalKept, put_apply]))
      rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
