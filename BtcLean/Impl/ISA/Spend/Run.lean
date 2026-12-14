import BtcLean.Script.Interpreter.RunStep

/-!
  # From one checked token to a finite Script return

  The loop invariant relates the remaining bytes and interpreter state
  to a machine state. A successful iteration consumes the entire token.
  Its byte width, opcode position and operation charge can all differ.

  Each client supplies the edge relation for its checked instructions
  and explicit external calls. The final return uses a separate decoder
  test and a checked instruction, even when the prefix admits calls.

  Checked claims:
  * A checked prefix composes with a return at the same machine state.
  * Local proofs for exhaustion, malformed reads, failed opcodes and
    successful iterations give a finite return for Interpreter.run.
  * Under the script size bound the same proof gives a return for
    evalState from the original input stack and validation weight.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {σ : Type} {edge checked : σ → σ → Prop} {ret : σ → Prop}
  {post : Except ScriptError ExecState → σ → Prop}

/-- A finite path reaches a return instruction. Its checked execution
establishes the postcondition for the specified interpreter result. -/
def RunReturn (edge checked : σ → σ → Prop) (ret : σ → Prop)
    (post : Except ScriptError ExecState → σ → Prop) (s : σ)
    (result : Except ScriptError ExecState) : Prop :=
  ∃ before after, Relation.ReflTransGen edge s before ∧ ret before ∧
    checked before after ∧ post result after

/-- A finite prefix to a returning computation preserves its result. -/
theorem RunReturn.prepend {s t : σ} {result : Except ScriptError ExecState}
    (prefixPath : Relation.ReflTransGen edge s t)
    (rest : RunReturn edge checked ret post t result) :
    RunReturn edge checked ret post s result := by
  obtain ⟨before, after, trace, tail⟩ := rest
  exact ⟨before, after, prefixPath.trans trace, tail⟩

/-- The four local obligations for the machine states that represent
the start of an interpreter iteration. -/
structure RunLoop (ctx : Context) (edge checked : σ → σ → Prop) (ret : σ → Prop)
    (atLoop : List UInt8 → ExecState → σ → Prop)
    (post : Except ScriptError ExecState → σ → Prop) : Prop where
  /-- At the end of the script the result depends on the open conditionals. -/
  exhausted : ∀ {state s}, atLoop [] state s →
    RunReturn edge checked ret post s
      (if state.conditions.isEmpty then .ok state else .error .unbalancedConditional)
  /-- A truncated token fails before the opcode can execute. -/
  malformed : ∀ {op tail state s}, atLoop (op :: tail) state s → Token.read op tail = none →
    RunReturn edge checked ret post s (.error .badOpcode)
  /-- A failed step returns the error from that opcode. -/
  failed : ∀ {op tail state s token rest err}, atLoop (op :: tail) state s →
    Token.read op tail = some (token, rest) →
    step ctx token (ctx.script.length - rest.length) state = .error err →
    RunReturn edge checked ret post s (.error err)
  /-- A successful iteration reaches the next represented state. -/
  advance : ∀ {bytes state s rest next}, atLoop bytes state s →
    RunStep ctx (bytes, state) (rest, next) →
    ∃ t, Relation.ReflTransGen edge s t ∧ atLoop rest next t

variable {ctx : Context} {atLoop : List UInt8 → ExecState → σ → Prop}

/-- From any represented iteration the machine returns after a finite
path with the result of the independent interpreter on the remaining bytes. -/
theorem RunLoop.returns_run (loop : RunLoop ctx edge checked ret atLoop post)
    {bytes : List UInt8} {state : ExecState} {s : σ} (start : atLoop bytes state s) :
    RunReturn edge checked ret post s (run ctx bytes state) := by
  induction size : bytes.length using Nat.strong_induction_on generalizing bytes state s with
  | h n ih =>
    cases bytes with
    | nil =>
      rw [run_nil]
      exact loop.exhausted start
    | cons op tail =>
      cases read : Token.read op tail with
      | none =>
        rw [run_cons_of_read_none _ read]
        exact loop.malformed start read
      | some pair =>
        obtain ⟨token, rest⟩ := pair
        rw [run_cons_of_read _ read]
        cases result : step ctx token (ctx.script.length - rest.length) state with
        | error err => exact loop.failed start read result
        | ok next =>
          obtain ⟨t, path, ready⟩ :=
            loop.advance (rest := rest) (next := next) start ⟨op, tail, token, rfl, read, result⟩
          have smaller := Token.read_progress read
          exact RunReturn.prepend path (ih rest.length (by omega) ready rfl)

/-- The machine returns the result of evalState from any represented
initial stack and weight when the script passes the entry size check. -/
theorem RunLoop.returns_evalState {flags : Flags} {version : SigVersion}
    {checker : SignatureChecker} {script : List UInt8} {weight : Int}
    {stack : List (List UInt8)} {s : σ}
    (loop : RunLoop ⟨flags, version, checker, script⟩ edge checked ret atLoop post)
    (size : version.isPreTapscript = true → script.length ≤ 10000)
    (start : atLoop script (ExecState.initial stack weight) s) :
    RunReturn edge checked ret post s (evalState flags version checker weight script stack) := by
  rw [evalState, ite_eq_right]
  · exact loop.returns_run start
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => Nat.not_lt_of_ge (size h.1) h.2

end BtcLean.Impl.ISA.Spend
