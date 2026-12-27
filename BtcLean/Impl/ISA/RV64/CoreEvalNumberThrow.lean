import BtcLean.Impl.ISA.RV64.CoreEvalCatch
import BtcLean.Impl.ISA.RV64.CoreEvalHelperNumberCall
import BtcLean.Impl.ISA.RV64.CoreThrowNumber

/-!
  # Calls that read a number that is too long on RV64

  This is the other half of `Stage.numberCall`.

  Checked claims:
  * `Stage.numberThrow`: if the reference does not accept the element as a
    number, the call ends in the common exit with the status 1. The call has
    to be one of the twelve in EvalScript.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script (ScriptNum.read)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out back : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n i room cap limit : Nat} {last : List UInt8} {rows : List StackRow} {u : State}
  {post : State → Prop}

/-- A bad number has more than `limit` bytes. -/
theorem read_none {bytes : List UInt8} (h : ScriptNum.read false limit bytes = none) :
    limit < bytes.length := by
  unfold ScriptNum.read at h
  split at h
  · assumption
  · simp at h

/-- The stack of the error, seen from EvalScript. -/
theorem throwSlots_eval (sp : Word) : spots (sp + 18446744073709551536#64) throwSlots =
    spots sp [(18446744073709535152#64, 16464)] := by
  simp only [throwSlots, spots, List.map_cons, List.map_nil, BitVec.add_assoc]
  rfl

/-- An element that is too long ends the script. -/
theorem Stage.numberThrow (h : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (stage : Stage H S base start E mine (k + 3) u.mem n old room last out cap rows [])
    (place : ∃ o ∈ numberCalls, evalEntry + word o = back)
    (pc : u.pc = coreRV64ReadNumberBase) (link : u.regs 1 = back) (lt : i < rows.length)
    (from_ : u.regs 11 = out + word (24 * i)) (largest : u.regs 13 = word limit)
    (hold : EvalHold E u.regs) (bad : ScriptNum.read false limit rows[i].bytes = none)
    (done : Failing p H lib post S base start E mine k 1) : Served p lib post u := by
  obtain ⟨o, mem, rfl⟩ := place
  have eq : E.sp + 18446744073709551536#64 + 80#64 = E.sp := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have inner : StackFrame S 16384 80 (E.sp + 18446744073709551536#64) :=
    fixed.frame.callee (taken := 80) eq.symm (by decide) (by decide) (by decide)
  refine numberThrows h helpers fixed.ses inner mem
    ⟨pc, rfl, link, hold.all.1.trans eq.symm, fun _ _ => rfl⟩ (stage.operand fixed lt .refl) from_
    largest (read_none bad) stage.work fun v site raised keep work => ?_
  rw [eq] at site
  rw [throwSlots_eval] at keep
  exact (stage.step fixed keep (by decide) (by decide) work).caught h.cover fixed site.pc
    (hold.back site) raised done

end BtcLean.Impl.ISA.RV64.CoreEval
