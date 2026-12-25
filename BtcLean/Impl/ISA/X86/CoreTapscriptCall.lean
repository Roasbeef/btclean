import BtcLean.Impl.ISA.X86.CoreTapscriptExecute
import BtcLean.Impl.ISA.X86.WitnessProgramRun

/-!
  # The call of ExecuteWitnessScript for a tapscript on x86-64

  The script path of VerifyWitnessProgram ends with a call of
  ExecuteWitnessScript for signature version 3. The script is the local
  object at offset 112 and the execution data is at offset 528, as for
  version 0.

  Checked claims:
  * The call has the result of the tapscript rule for the given items.
  * The script object and the local variables stay as they are.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Impl.ISA.X86.Witness
open BtcLean.Script (ScriptError)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs data back src : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k cap cost : Nat} {code : List UInt8} {rows : List StackRow}
  {items : List (List UInt8)} {u : State} {post : State → Prop}
  {result : Except ScriptError (List (List UInt8))}

/-- The call for a tapscript with the state of VerifyWitnessProgram around it. -/
theorem runTapscript (world : ProgramSetting p H lib S base start fs C) (tap : TapLinked p base)
    (policy : C.flags &&& 524288#64 = 0)
    (runs : EvalFrom p H lib S base u.mem fs (C.execute u.regs back data code 3) items cost result)
    (input : RowsInput H p.readable S base src rows) (same : stackItems rows = items)
    (small : code.length ≤ 10000) (user : back.toNat < 2 ^ 47)
    (script : HeapScript u.mem (C.sp + 112#64) data cap code)
    (h : FrameState H S base start programShape C.sp C.rest mine (k + cost + rows.length + 1)
      u.mem C.cells (scriptBlocks data cap))
    (pc : u.pc = executeEntry) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp + 18446744073709551592#64) (itemsArg : u.regs 7 = src)
    (countArg : u.regs 6 = word rows.length) (scriptArg : u.regs 2 = C.sp + 112#64)
    (flagsArg : u.regs 1 = (C.flags.truncate 32).zeroExtend 64) (versionArg : u.regs 8 = 3)
    (checkerArg : u.regs 9 = C.checker)
    (pushed : Cells u.mem C.sp [(18446744073709551592#64, 8, back),
      (18446744073709551600#64, 8, C.sp + 528#64), (18446744073709551608#64, 8, C.err)])
    (next : ∀ v, CallSite (C.sp + 18446744073709551600#64) fs u.regs back v →
      (v.regs 0).truncate 8 = (spendValue (tapRule code items result)).truncate 8 →
      readLE v.mem C.err 4 = spendStatus (tapRule code items result) →
      HeapScript v.mem (C.sp + 112#64) data cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells
        (scriptBlocks data cap) → Served p lib post v) :
    Served p lib post u := by
  have errIn : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
  have gap : Apart (C.sp + 528#64, 121) (C.err, 4) :=
    (world.fixed.apart _ errIn).mono
      (programShape.slots (os := [(528#64, 121)]) (by decide) _ (by simp [spots]))
  exact callAround (version := 3) world (small.trans (by decide)) user script h pc tls df top
    itemsArg countArg scriptArg flagsArg versionArg (by decide) checkerArg pushed
    (fun world' entry next => tapScript world' tap rfl policy gap runs input same entry next) next

end BtcLean.Impl.ISA.X86.CoreTapscript
