import BtcLean.Impl.ISA.X86.InterpreterEmpty
import BtcLean.Impl.ISA.X86.InterpreterTooLong

/-!
  # Core x86-64 EvalScript agrees with the reference

  The proof runs the function from its first instruction to its return, for
  any script and all three signature versions. It needs one thing from
  outside: a proof for each opcode in the script.

  Checked claims:
  * `evalCall`: the return value, the status and the final stack are those
    of the reference interpreter. The script stack may start with up to 1000
    elements, and the script may be empty.
  * `evalScript`: the same before tapscript, with proofs of the opcodes that
    do not depend on the call.
  * The storage requests are at most the bound of `Budgeted`.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (Budgeted Counted longPushes longPushes_short)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context SigVersion CheckContext ScriptError ExecState)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {fs exec out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {j k cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : CheckContext} {flags : Script.Flags} {version : SigVersion}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {weight : Int}
  {long : Prop}

/-- The static vectors were made at the start of the program, and the
prologue does not change them. -/
private theorem prepared (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem fs E)
    (entry : EvalEntry p H S base fs E exec out cap rows mine k u) :
    ∀ g ∈ staticGuards, readLE u.mem (evalEntry + g) 1 = 1 ∧
      UserSpan p.readable (evalEntry + g) 1 ∧
      ∀ r ∈ entryRanges E exec, Apart r (evalEntry + g, 1) := by
  have inside : ∀ r ∈ entryRanges E exec, Part r S := by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨caller.errInside, (execParts E.execSize_ge).1.trans entry.execInside,
      (execParts E.execSize_ge).2.trans entry.execInside,
      (E.slot 0#64 1856 (by decide)).trans caller.frame.inside⟩
  intro g mem
  obtain ⟨set_, read, own, away⟩ := services.statics g mem
  exact ⟨(entry.work.read own away.reads).trans set_, read, fun r mem =>
    away.mono (inside r mem)⟩

/-- EvalScript has the result of the reference interpreter if the handler of
each opcode in the script has it in this call. The reference may stop at a
number that is too long only if `long` holds. -/
theorem evalCall {P : UInt8 → Prop} {cost : UInt8 → Nat} {c : Context}
    (runs : ∀ z op, P op → OpcodeRunIf long p H lib S base u.mem fs (E.at_ z) c mine (cost op) op)
    (around : EvalAround p H lib S base u.mem fs E table tx cache ctx c encode pair)
    (entry : EvalEntry p H S base fs E exec out cap rows mine
      (j + k + longPushes E.code.length + wide rows.length) u)
    (tap : E.version = 3#64 → TapEntry u.mem E weight ∧ 0 ≤ weight ∧ weight < 2 ^ 63)
    (covered : Budgeted P cost k E.code) (few : rows.length ≤ 4000000)
    (numbers : Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows) =
      .error .invalidNumber → long)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem fs E mine j
      (Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u := by
  have fixed := around.fixed
  have statics := prepared around.services fixed.toEvalCaller entry
  by_cases empty : E.code = []
  · have accepts : Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows) =
        .ok (stackItems rows) := by
      rw [empty, Script.Interpreter.eval_nil]
    refine evalEmpty fixed entry empty statics fun v done => next v out cap rows ?_
    rw [accepts]
    exact ⟨done.site, done.value, done.status, done.items, done.stack, done.short,
      done.work.fewer.fewer.fewer, done.trail⟩
  obtain ⟨t, path, site, keep, cells, ready, position⟩ := entry.reaches fixed empty statics
  have h := entry.between (weight := weight) fixed keep cells fun is =>
    (tap is).1.held is entry keep ready position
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
        exact (tap is).1.err⟩
  have counted : Counted 0 (.initial (stackItems rows) weight) :=
    ⟨Nat.zero_le _, le_rfl, le_rfl, by
      change (stackItems rows).length + 0 ≤ 4000000
      rw [stackItems_length]
      exact few, Nat.zero_le _⟩
  exact .code path ((loopRuns covered E 0 _ runs around data rfl (Nat.zero_le _)
    (entry.cursor.trans (by simp [word])) counted (fun is => (tap is).2)
    (fun bad => numbers (by rw [bad]; rfl)) (ended fixed next)).1 empty t _ site
      (by change Between _ _ _ _ _ _
            (j + k + longPushes E.code.length + wide (stackItems rows).length) _ _ _
          rwa [stackItems_length]))

/-- Before tapscript the proofs of the opcodes can use the facts about the
whole call. -/
theorem evalEcdsa {P : UInt8 → Prop} {cost : UInt8 → Nat}
    (runs : ∀ z op, P op → version.isPreTapscript = true →
      EvalAround p H lib S base u.mem fs (E.at_ z) table tx cache ctx
        ⟨flags, version, ctx.spendChecker.signatureChecker none none, E.code⟩ encode pair →
      OpcodeRunIf long p H lib S base u.mem fs (E.at_ z)
        ⟨flags, version, ctx.spendChecker.signatureChecker none none, E.code⟩ mine (cost op) op)
    (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem fs E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base fs E exec out cap rows mine
      (j + (k + wide rows.length)) u)
    (covered : Budgeted P cost k E.code) (few : rows.length ≤ 4000000)
    (numbers : Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight E.code
      (stackItems rows) = .error .invalidNumber → long)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem fs E mine j
      (Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight E.code
        (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u := by
  have old : version.isPreTapscript = true := by
    rcases spend.ecdsa with eq | eq <;> rw [eq] <;> rfl
  by_cases long : 10000 < E.code.length
  · rw [Script.Interpreter.eval_of_length_gt _ old long] at next
    exact evalTooLong caller entry spend.notTap long (prepared services caller entry)
      fun v done => next v out cap rows ⟨done.site, done.value, done.status, done.items,
        done.stack, done.short, done.work.fewer, done.trail⟩
  have fixed : EvalFixed p H lib S base u.mem fs E :=
    ⟨caller, EvalCall.limit_old spend.notTap ▸ Nat.le_of_not_lt long⟩
  have around : EvalAround p H lib S base u.mem fs E table tx cache ctx
      ⟨flags, version, ctx.spendChecker.signatureChecker none none, E.code⟩ encode pair :=
    .of_spend services fixed spend rfl rfl
  exact evalCall (fun z op mem => runs z op mem old (around.at_ z)) around
    (by rwa [longPushes_short ((not_lt.mp long).trans (by decide)), Nat.add_zero, Nat.add_assoc])
    (fun is => absurd is spend.notTap) covered few numbers next

/-- Before tapscript a general proof for each opcode is enough. -/
theorem evalScript {P : UInt8 → Prop} {cost : UInt8 → Nat}
    (runs : ∀ op, P op → EcdsaRuns (cost op) op)
    (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem fs E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base fs E exec out cap rows mine
      (j + (k + wide rows.length)) u)
    (covered : Budgeted P cost k E.code) (few : rows.length ≤ 4000000)
    (numbers : Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight E.code
      (stackItems rows) ≠ .error .invalidNumber)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem fs E mine j
      (Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight E.code
        (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalEcdsa (flags := flags) (version := version) (ctx := ctx) (long := False)
    (fun _ op mem old around => runs op mem old around) services caller spend entry covered few
    numbers next

end BtcLean.Impl.ISA.X86.Interpreter
