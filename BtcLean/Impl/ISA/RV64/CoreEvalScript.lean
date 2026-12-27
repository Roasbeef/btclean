import BtcLean.Impl.ISA.RV64.CoreEvalEmpty
import BtcLean.Impl.ISA.RV64.CoreEvalExit
import BtcLean.Impl.ISA.RV64.CoreEvalTooLong

/-!
  # Core RV64 EvalScript agrees with the reference

  The proof runs the function from its first instruction to its return, for
  any script and all three signature versions. It needs one thing from
  outside: a proof for each opcode in the script.

  Checked claims:
  * `evalCall`: the return value, the status and the final stack are those
    of the reference interpreter. The script stack may start with up to 1000
    elements, and the script may be empty.
  * `evalScript`: the same before tapscript, with proofs of the opcodes that
    do not depend on the call. The script may also be too long.
  * The storage requests are at most the bound of `Budgeted`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (Budgeted Counted longPushes longPushes_short)
open BtcLean.Script (Context ExecState ScriptError SigVersion CheckContext)
open BtcLean.Secp256k1 (Point)
open CoreSpend

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell exec out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {j k cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : CheckContext} {flags : Script.Flags} {version : SigVersion}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {weight : Int}
  {long : Prop}

/-- EvalScript has the result of the reference interpreter if the handler of
each opcode in the script has it in this call. The reference may stop at a
number that is too long only if `long` holds. -/
theorem evalCall {P : UInt8 → Prop} {cost : UInt8 → Nat} {c : Context}
    (runs : ∀ z op, P op → OpcodeRunIf long p H lib S base u.mem (E.at_ z) c mine (cost op) op)
    (around : EvalAround p H lib S base u.mem cell E table tx cache ctx c encode pair)
    (entry : EvalEntry p H S base E exec out cap rows mine
      (j + k + longPushes E.code.length + wide rows.length) u)
    (tap : E.version = 3#64 → TapEntry u.mem E weight ∧ 0 ≤ weight ∧ weight < 2 ^ 63)
    (covered : Budgeted P cost k E.code) (few : rows.length ≤ 4000000)
    (numbers : Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows) =
      .error .invalidNumber → long)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine j
      (Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u := by
  have fixed := around.fixed
  have services := around.services
  by_cases empty : E.code = []
  · have accepts : Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows) =
        .ok (stackItems rows) := by
      rw [empty, Script.Interpreter.eval_nil]
    refine evalEmpty fixed entry services empty fun v done => next v out cap rows ?_
    rw [accepts]
    exact { done with work := done.work.fewer.fewer.fewer }
  have short : (c.sigVersion.isPreTapscript && decide (10000 < E.code.length)) = false := by
    cases old : c.sigVersion.isPreTapscript with
    | false => rfl
    | true =>
      have := fixed.short fun is => by
        rw [around.tap.mp is] at old
        cases old
      rw [Bool.true_and, decide_eq_false (by omega)]
  have whole : Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows) =
      (Script.Interpreter.run c E.code (.initial (stackItems rows) weight)).map (·.stack) := by
    unfold Script.eval Script.evalState
    rw [short, around.code]
    rfl
  rw [whole] at next numbers
  have data : EvalExec S E := by
    have at_ := entry.execAt
    exact ⟨at_ ▸ entry.execInside, at_ ▸ entry.execApart, at_ ▸ entry.execVec,
      at_ ▸ entry.blocks _ List.mem_cons_self, fun is => by
        rw [show E.execSize = 121 from ite_eq_left is]
        exact (tap is).1.err, at_ ▸ entry.execEven⟩
  have counted : Counted 0 (.initial (stackItems rows) weight) :=
    ⟨Nat.zero_le _, le_rfl, le_rfl, by
      change (stackItems rows).length + 0 ≤ 4000000
      rw [stackItems_length]
      exact few, Nat.zero_le _⟩
  refine entry.reaches fixed services empty (weight := weight) (fun is => (tap is).1)
    fun t site h => ?_
  exact (loopRuns covered E 0 _ runs around data rfl (Nat.zero_le _)
    (entry.cursor.trans (by simp [word])) counted (fun is => (tap is).2)
    (fun bad => numbers (by rw [bad]; rfl)) (ended fixed next)).1 empty t _ site
      (by change Between _ _ _ _ _ _
            (j + k + longPushes E.code.length + wide (stackItems rows).length) _ _ _
          rwa [stackItems_length])

/-- Before tapscript the proofs of the opcodes can use the facts about the
whole call. The script may also have too many bytes. -/
theorem evalEcdsa {P : UInt8 → Prop} {cost : UInt8 → Nat}
    (runs : ∀ z op, P op → version.isPreTapscript = true →
      EvalAround p H lib S base u.mem cell (E.at_ z) table tx cache ctx
        ⟨flags, version, ctx.spendChecker.signatureChecker none none, E.code⟩ encode pair →
      OpcodeRunIf long p H lib S base u.mem (E.at_ z)
        ⟨flags, version, ctx.spendChecker.signatureChecker none none, E.code⟩ mine (cost op) op)
    (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem cell E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base E exec out cap rows mine (j + (k + wide rows.length)) u)
    (covered : Budgeted P cost k E.code) (few : rows.length ≤ 4000000)
    (numbers : Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight E.code
      (stackItems rows) = .error .invalidNumber → long)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine j
      (Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight E.code
        (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u := by
  have old : version.isPreTapscript = true := by
    rcases spend.ecdsa with eq | eq <;> rw [eq] <;> rfl
  by_cases large : 10000 < E.code.length
  · rw [Script.Interpreter.eval_of_length_gt _ old large] at next
    exact evalTooLong caller entry services spend.notTap large fun v done => next v out cap rows
      { done with work := done.work.fewer }
  have small : E.code.length ≤ E.limit := by
    rw [EvalCall.limit_old spend.notTap]
    exact not_lt.mp large
  have around : EvalAround p H lib S base u.mem cell E table tx cache ctx
      ⟨flags, version, ctx.spendChecker.signatureChecker none none, E.code⟩ encode pair :=
    .of_spend services { caller with small } spend rfl rfl
  exact evalCall (fun z op mem => runs z op mem old (around.at_ z)) around
    (by rwa [longPushes_short ((not_lt.mp large).trans (by decide)), Nat.add_zero, Nat.add_assoc])
    (fun is => absurd is spend.notTap) covered few numbers next

/-- Before tapscript a general proof for each opcode is enough. The script
may also be too long. -/
theorem evalScript {P : UInt8 → Prop} {cost : UInt8 → Nat}
    (runs : ∀ op, P op → EcdsaRuns (cost op) op)
    (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem cell E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base E exec out cap rows mine (j + (k + wide rows.length)) u)
    (covered : Budgeted P cost k E.code) (few : rows.length ≤ 4000000)
    (numbers : Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight E.code
      (stackItems rows) ≠ .error .invalidNumber)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine j
      (Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight E.code
        (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalEcdsa (flags := flags) (version := version) (ctx := ctx) (long := False)
    (fun _ op mem old around => runs op mem old around) services caller spend entry covered few
    numbers next

end BtcLean.Impl.ISA.RV64.CoreEval
