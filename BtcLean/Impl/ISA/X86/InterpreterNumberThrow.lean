import BtcLean.Impl.ISA.X86.InterpreterCatch
import BtcLean.Impl.ISA.X86.InterpreterHelperNumberCall

/-!
  # Calls that read a number that is too long on x86-64

  This is the other half of `Stage.numberCall`.

  Checked claims:
  * `Stage.numberThrow`: if the reference does not accept the element as a
    number, the call ends in the common exit with the status 1. The call has
    to be one of the twelve in EvalScript.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ScriptNum.read)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n i room cap limit : Nat} {last : List UInt8} {rows : List StackRow} {g : Nat → Word}
  {back : Word} {u : State} {post : State → Prop}

/-- A bad number has more than `limit` bytes. -/
theorem read_none {bytes : List UInt8} (h : ScriptNum.read false limit bytes = none) :
    limit < bytes.length := by
  unfold ScriptNum.read at h
  split at h
  · assumption
  · simp at h

/-- The stack of the error, seen from EvalScript. -/
theorem throwSlots_eval (sp : Word) : spots (sp + 18446744073709551536#64) throwSlots =
    spots sp [(18446744073709535144#64, 16472)] := by
  simp only [throwSlots, spots, List.map_cons, List.map_nil, BitVec.add_assoc]
  rfl

/-- An element that is too long ends the script. -/
theorem Stage.numberThrow (h : Throwing p H F lib S base) (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (stage : Stage H S base start E mine (k + 3) u.mem n old room last out cap rows [])
    (place : ∃ o ∈ numberCalls, evalEntry + word o = back)
    (call : Calling E.sp fs g m coreAMD64ReadNumberBase back u)
    (df : u.directionFlag = false) (lt : i < rows.length)
    (from_ : u.regs 6 = out + word (24 * i)) (largest : u.regs 1 = word limit)
    (bad : ScriptNum.read false limit rows[i].bytes = none) (frame : g 5 = E.sp + 1840#64)
    (script : g 12 = E.script) (done : Failing p H lib post S base start fs E mine k 1) :
    Served p lib post u := by
  obtain ⟨o, mem, rfl⟩ := place
  have eq : E.sp + 18446744073709551536#64 + 80#64 = E.sp := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have inner : StackFrame S 16392 80 (E.sp + 18446744073709551536#64) :=
    fixed.frame.callee (taken := 80) eq.symm (by decide) (by decide) (by decide)
  refine numberThrows h helpers fixed.ses inner mem (by rw [eq]; exact call) df
    (stage.operand fixed lt .refl) from_ largest (read_none bad) stage.work
    fun v site raised keep work => ?_
  rw [eq] at site
  rw [throwSlots_eval] at keep
  exact (stage.step fixed keep (by decide) (by decide) work).caught h fixed
    (.back site frame script) raised done

end BtcLean.Impl.ISA.X86.Interpreter
