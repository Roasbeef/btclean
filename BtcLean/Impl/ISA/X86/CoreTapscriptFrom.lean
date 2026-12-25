import BtcLean.Impl.ISA.X86.WitnessScriptVerdict

/-!
  # The run of x86-64 ExecuteWitnessScript from its call of EvalScript

  The tapscript path of ExecuteWitnessScript differs from the path of
  version 0 only before offset 760, where both call EvalScript. So the
  proof for tapscripts takes the run from that call as a premise. For
  version 0 the premise follows from a run of EvalScript.

  Checked claims:
  * Every run of EvalScript for version 0 gives the premise.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (EvalRuns)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Impl.ISA.X86.Witness
open BtcLean.Script (ScriptError)

/-- From the call of EvalScript at offset 760, ExecuteWitnessScript returns
the verdict of version 0 for `result` with the stack `items`, at the cost
`cost`, in every setting of the call. -/
def EvalFrom (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (fs : Word) (C : ExecuteCall) (items : List (List UInt8))
    (cost : Nat) (result : Except ScriptError (List (List UInt8))) : Prop :=
  ∀ {mine : List (Word × Nat)} {k : Nat} {out : Word} {cap : Nat} {rows : List StackRow}
    {u : State} {post : State → Prop},
    ExecuteSetting p H lib S base start fs C →
    ExecuteStage H S base start C mine (k + cost) u.mem C.cells out cap rows →
    stackItems rows = items → (∀ row ∈ rows, row.bytes.length ≤ 520) →
    u.pc = executeEntry + 760 → u.fsBase = fs → u.directionFlag = false → u.regs 4 = C.sp →
    u.regs 5 = C.sp + 144#64 → u.regs 14 = C.script →
    (∀ v, ExecuteDone p H S base start fs C mine k (spendValue (leftRule result))
      (spendStatus (leftRule result)) v → Served p lib post v) →
    Served p lib post u

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs : Word} {C : ExecuteCall} {items : List (List UInt8)} {cost : Nat}
  {result : Except ScriptError (List (List UInt8))}

/-- A run of EvalScript for version 0 gives the run from its call. -/
theorem EvalFrom.of_runs
    (runs : EvalRuns p H lib S base fs C.flags C.checker C.version C.code items cost result)
    (old : C.version = 1) : EvalFrom p H lib S base start fs C items cost result :=
  fun world h same short pc tls df top frame script next =>
    runItems world runs old h same short pc tls df top frame script
      fun _ _ _ _ pc tls df top frame value code left short h =>
        executeVerdict world h short pc tls df top frame value code left next

end BtcLean.Impl.ISA.X86.CoreTapscript
