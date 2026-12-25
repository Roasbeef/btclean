import BtcLean.Impl.ISA.RV64.CoreEvalEmpty
import BtcLean.Impl.ISA.RV64.CoreEvalExit
import BtcLean.Impl.ISA.RV64.CoreEvalTooLong

/-!
  # Core RV64 EvalScript agrees with the reference

  The proof runs the function from its first instruction to its return, for
  any script. It needs one thing from outside: a proof of `OpcodeRuns` for
  each opcode in the script.

  Checked claims:
  * `evalScript`: the return value, the status and the final stack are those
    of the reference interpreter. The script stack may start with up to 1000
    elements, and the script may be empty or too long.
  * The storage requests are at most the bound of `Budgeted`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (Budgeted Counted)
open BtcLean.Script (ExecState ScriptError SigVersion SpendContext)
open BtcLean.Secp256k1 (Point)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell exec out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {j k cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {weight : Int}

/-- EvalScript has the result of the reference interpreter on every script
whose opcodes have a proof, unless the reference stops at a number that is
too long. -/
theorem evalScript {P : UInt8 → Prop} {cost : UInt8 → Nat}
    (runs : ∀ op, P op → OpcodeRuns (cost op) op)
    (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem cell E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base E exec out cap rows mine (j + k) u)
    (covered : Budgeted P cost k E.code) (few : rows.length ≤ 1000)
    (numbers : Script.eval flags version (ctx.signatureChecker none none) weight E.code
      (stackItems rows) ≠ .error .invalidNumber)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine j
      (Script.eval flags version (ctx.signatureChecker none none) weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u := by
  have pre : version.isPreTapscript = true := by
    rcases spend.ecdsa with eq | eq <;> rw [eq] <;> rfl
  by_cases long : 10000 < E.code.length
  · rw [Script.Interpreter.eval_of_length_gt _ pre long] at next
    exact evalTooLong caller entry services long fun v done => next v out cap rows
      { done with work := done.work.fewer }
  have fixed : EvalFixed p H lib S base u.mem cell E := { caller with small := not_lt.mp long }
  by_cases empty : E.code = []
  · have accepts : Script.eval flags version (ctx.signatureChecker none none) weight E.code
        (stackItems rows) = .ok (stackItems rows) := by
      rw [empty, Script.Interpreter.eval_nil]
    refine evalEmpty fixed entry services empty fun v done => next v out cap rows ?_
    rw [accepts]
    exact { done with work := done.work.fewer }
  have whole : Script.eval flags version (ctx.signatureChecker none none) weight E.code
      (stackItems rows) = (Script.Interpreter.run ⟨flags, version, ctx.signatureChecker none none,
        E.code⟩ E.code (.initial (stackItems rows) weight)).map (·.stack) := by
    unfold Script.eval Script.evalState
    rw [pre, Bool.true_and, decide_eq_false long]
    rfl
  rw [whole] at next numbers
  have around : EvalAround p H lib S base u.mem cell E table tx cache ctx
      ⟨flags, version, ctx.signatureChecker none none, E.code⟩ encode pair :=
    ⟨services, fixed, spend, rfl, rfl⟩
  have data : EvalExec S E := by
    have at_ := entry.execAt
    exact ⟨at_ ▸ entry.execInside, at_ ▸ entry.execApart, at_ ▸ entry.execVec,
      at_ ▸ entry.blocks _ List.mem_cons_self, at_ ▸ entry.execEven⟩
  have counted : Counted 0 (.initial (stackItems rows) weight) :=
    ⟨Nat.zero_le _, le_rfl, le_rfl, by
      change (stackItems rows).length + 0 ≤ 1000
      rw [stackItems_length]
      exact few⟩
  refine entry.reaches fixed services empty (weight := weight) fun t site h => ?_
  exact (loopRuns runs covered E 0 _ around data rfl (Nat.zero_le _)
    (entry.cursor.trans (by simp [word])) counted (fun bad => numbers (by rw [bad]; rfl))
    (ended fixed next)).1 empty t _ site h

end BtcLean.Impl.ISA.RV64.CoreEval
