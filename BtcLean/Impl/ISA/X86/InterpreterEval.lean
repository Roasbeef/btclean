import BtcLean.Impl.ISA.X86.InterpreterEmpty

/-!
  # Core x86-64 EvalScript agrees with the reference

  The proof runs the function from its first instruction to its return. The
  script may be any simple script: pushes, OP_DUP, OP_HASH160, OP_EQUAL,
  OP_EQUALVERIFY and OP_CHECKSIG in any order. It may be empty.

  Checked claims:
  * The return value, the status and the final stack are those of the
    reference interpreter.
  * The stack elements and the tokens are at most 682 together.
  * At most 23 storage requests are made for each token.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleScript simpleState)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion SpendContext ScriptError ExecState)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs exec out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k cap tokens : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {weight : Int}
  {result : Except ScriptError (List (List UInt8))} {v : State} {a : Word}

/-- The return does not depend on the last position of the reader. -/
private theorem EvalDone.of_at
    (h : EvalDone p H S base start fs (E.at_ a) mine k result out cap rows v) :
    EvalDone p H S base start fs E mine k result out cap rows v :=
  ⟨h.site, h.value, h.status, h.items, h.stack, h.short, h.work, h.trail⟩

/-- The exit of the loop leads back to the caller. -/
private theorem returns (fixed : EvalFixed p H lib S base start fs E)
    {result : Except ScriptError ExecState}
    (next : ∀ v out cap rows, EvalDone p H S base start fs E mine k (result.map (·.stack)) out cap
      rows v → Served p lib post v) : Ended p H lib post S base start fs E mine k result := by
  cases result with
  | error e =>
    intro a v n old room last out cap rows site r13 r15 r14 status h
    exact evalExit (fixed.at_ a) h site r13 r15 (result := .error e) r14
      (status.trans (by rw [statusOf]; exact BitVec.ofNat_toNat ..)) (fun _ eq => by cases eq)
      fun w done => next w out cap rows done.of_at
  | ok s =>
    intro a v n old room last out cap rows site r13 r15 r14 status items h
    exact evalExit (fixed.at_ a) h site r13 r15 (result := .ok s.stack) r14 status
      (fun _ eq => by cases eq; exact items) fun w done => next w out cap rows done.of_at

/-- EvalScript has the result of the reference interpreter. -/
theorem evalScript (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base u.mem fs E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base fs E exec out cap rows mine (k + 23 * tokens) u)
    (simple : SimpleScript tokens E.code) (few : rows.length + tokens ≤ 682)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem fs E mine k
      (Script.eval flags version (ctx.signatureChecker none none) weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u := by
  have inside : ∀ r ∈ entryRanges E exec, Part r S := by
    simp only [entryRanges, spots, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fixed.errInside, entry.execInside,
      (E.slot 0#64 1856 (by decide)).trans fixed.frame.inside⟩
  have statics : ∀ g ∈ staticGuards, readLE u.mem (evalEntry + g) 1 = 1 ∧
      UserSpan p.readable (evalEntry + g) 1 ∧
      ∀ r ∈ entryRanges E exec, Apart r (evalEntry + g, 1) := fun g mem => by
    obtain ⟨set_, read, own, away⟩ := services.statics g mem
    exact ⟨(entry.work.read own away.reads).trans set_, read, fun r mem =>
      away.mono (inside r mem)⟩
  by_cases empty : E.code = []
  · have accepts : Script.eval flags version (ctx.signatureChecker none none) weight E.code
        (stackItems rows) = .ok (stackItems rows) := by
      rw [empty, Script.Interpreter.eval_nil]
    refine evalEmpty fixed entry empty statics fun v done => next v out cap rows ?_
    rw [accepts]
    exact ⟨done.site, done.value, done.status, done.items, done.stack, done.short,
      done.work.fewer, done.trail⟩
  obtain ⟨t, path, site, keep, cells⟩ := entry.reaches fixed empty statics
  have h := entry.stage fixed keep cells
  have pre : version.isPreTapscript = true := by
    rcases spend.ecdsa with eq | eq <;> rw [eq] <;> rfl
  have whole : Script.eval flags version (ctx.signatureChecker none none) weight E.code
      (stackItems rows) = (Script.Interpreter.run ⟨flags, version, ctx.signatureChecker none none,
        E.code⟩ E.code (simpleState (stackItems rows) 0 0 weight)).map (·.stack) := by
    unfold Script.eval Script.evalState
    rw [pre, Bool.true_and, decide_eq_false (by have := fixed.small; omega)]
    rfl
  rw [whole] at next
  refine .code path ((loopRuns services rfl simple E 0 0 0 (stackItems rows) fixed spend rfl rfl
    (Nat.zero_le _) (entry.cursor.trans (by simp [word])) (by rw [stackItems_length]; exact few)
    (by decide) (returns fixed next)).1 empty t 0 0 [] out cap rows site rfl h)

end BtcLean.Impl.ISA.X86.Interpreter
