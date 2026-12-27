import BtcLean.Impl.ISA.RV64.CoreTapscriptNarrow

/-!
  # The run of RV64 ExecuteWitnessScript from its call of EvalScript

  The tapscript path of ExecuteWitnessScript differs from the path of
  version 0 only before offset 494, where both call EvalScript. So the
  proof for tapscripts takes the run from that call as a premise. For
  version 0 the premise follows from a run of EvalScript.

  The premise also gets the facts that ExecuteWitnessScript checks before a
  tapscript: at most 1000 items of at most 520 bytes, and the execution data
  as at the entry. Before the call the proofs see the narrow call, which
  keeps the execution data; `EvalNarrow` is the premise as they use it.

  Checked claims:
  * `EvalFrom.of_runs`: every run of EvalScript for the older versions gives the premise.
  * `EvalFrom.narrow`: the premise gives the one for the narrow call.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (leftRule)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError)
open CoreEval (EvalRuns)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open CoreWitness

/-- From the call of EvalScript at offset 494, ExecuteWitnessScript returns
the verdict of version 0 for `result` with the stack `items`, at the cost
`cost`, in every setting of the call. The stack has at most 1000 items, and
the execution data has the bytes from the entry. -/
def EvalFrom (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (C : ExecuteCall) (items : List (List UInt8)) (cost : Nat)
    (result : Except ScriptError (List (List UInt8))) : Prop :=
  ∀ {mine : List (Word × Nat)} {k : Nat} {out : Word} {cap : Nat} {rows : List StackRow}
    {u : State} {post : State → Prop},
    ExecuteSetting p H lib S base start C →
    ExecuteStage H S base start C mine (k + cost) u.mem C.cells out cap rows →
    (∀ x, Hits (C.exec, C.execSize) x → u.mem x = start x) →
    stackItems rows = items → rows.length ≤ 1000 → (∀ row ∈ rows, row.bytes.length ≤ 520) →
    VerifySite C.main (executeEntry + 494) u →
    (∀ v, ExecuteDone p H S base start C mine k (spendValue (leftRule result))
      (spendStatus (leftRule result)) v → Served p lib post v) →
    Served p lib post u

/-- The same from a state of the narrow call, which has kept the execution
data. -/
def EvalNarrow (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (C : ExecuteCall) (items : List (List UInt8)) (cost : Nat)
    (result : Except ScriptError (List (List UInt8))) : Prop :=
  ∀ {mine : List (Word × Nat)} {k : Nat} {out : Word} {cap : Nat} {rows : List StackRow}
    {u : State} {post : State → Prop},
    ExecuteStage H S base start C.narrow mine (k + cost) u.mem C.cells out cap rows →
    stackItems rows = items → rows.length ≤ 1000 → (∀ row ∈ rows, row.bytes.length ≤ 520) →
    VerifySite C.main (executeEntry + 494) u →
    (∀ v, ExecuteDone p H S base start C mine k (spendValue (leftRule result))
      (spendStatus (leftRule result)) v → Served p lib post v) →
    Served p lib post u

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {C : ExecuteCall} {items : List (List UInt8)} {cost : Nat}
  {result : Except ScriptError (List (List UInt8))}

/-- A run of EvalScript for one of the older versions gives the run from its
call. -/
theorem EvalFrom.of_runs
    (runs : EvalRuns p H lib S base C.cell C.flags C.checker C.version C.code items cost result)
    (old : C.version = 0 ∨ C.version = 1) : EvalFrom p H lib S base start C items cost result :=
  fun world h _ same _ short site next =>
    runItems world runs old h same short site fun _ _ _ _ site value code left short h =>
      executeVerdict world h short site value code left next

/-- The premise for the call gives the one for the narrow call. -/
theorem EvalFrom.narrow (runs : EvalFrom p H lib S base start C items cost result)
    (world : ExecuteSetting p H lib S base start C) (own : H.Owned start C.exec C.execSize)
    (gap : Apart (C.exec, C.execSize) (C.err, 4)) :
    EvalNarrow p H lib S base start C items cost result :=
  fun h same few short site next =>
    runs world h.widen (h.kept world.fixed own gap) same few short site next

end BtcLean.Impl.ISA.RV64.CoreTapscript
