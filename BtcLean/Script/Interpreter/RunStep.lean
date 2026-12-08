import BtcLean.Script.Interpreter.OpcodePosition

/-!
  # The opcode position at every step of a run

  `toNat_ofNat_opcodePosition` (`OpcodePosition.lean`) bounds the opcode
  position after a successful run. A tapscript `OP_CODESEPARATOR` records
  the position at the step that executes it, as `UInt32.ofNat`, and a later
  signature check commits to that recorded value. This module bounds the
  position at every intermediate step, whether or not the run later
  succeeds.

  `RunStep` is one iteration of `Interpreter.run` as a relation on the
  remaining bytes and the state: read one token, then take one successful
  `step`. A pair reachable by `RunStep` steps is a state the run actually
  passes through (`run_eq_of_reflTransGen_runStep`). Each such step
  advances the position by one and consumes at least one byte, so the
  position plus the remaining bytes never grows
  (`opcodePosition_add_length_le_of_reflTransGen_runStep`). From the start
  of a script, every state that still has a token to execute has a
  position below the script length, and the tapscript `OP_CODESEPARATOR`
  executed there records exactly `UInt32.ofNat` of that position
  (`step_codeSeparator_tapscript`).

  Checked claims:
  * `run_eq_of_reflTransGen_runStep`: running from a pair is running from
    any pair it reaches by `RunStep` steps.
  * `opcodePosition_add_length_le_of_reflTransGen_runStep`: along `RunStep`
    steps the position plus the number of remaining bytes does not grow.
  * `opcodePosition_lt_of_reflTransGen_runStep`: a state reached from the
    start of a script with a token still to execute has a position below
    the script length.
  * `toNat_ofNat_opcodePosition_of_reflTransGen_runStep`: so, for a script
    shorter than `2 ^ 32` bytes, `UInt32.ofNat` of that position does not
    wrap.
  * `step_codeSeparator_tapscript`: in an executing tapscript branch, a
    successful step on `OP_CODESEPARATOR` records `UInt32.ofNat` of the
    position of the state it starts from.
-/

namespace BtcLean.Script

namespace Interpreter

/-- One iteration of `run` as a relation on pairs of remaining bytes and
state: the remaining bytes start with a token that reads, the step on that
token succeeds, and the result is the bytes after the token with the state
after the step. -/
def RunStep (ctx : Context) (a b : List UInt8 × ExecState) : Prop :=
  ∃ op tail token, a.1 = op :: tail ∧ Token.read op tail = some (token, b.1) ∧
    step ctx token (ctx.script.length - b.1.length) a.2 = .ok b.2

/-- Running from a pair of remaining bytes and state is the same as running
from any pair it reaches by `RunStep` steps. -/
theorem run_eq_of_reflTransGen_runStep {ctx : Context} {a b : List UInt8 × ExecState}
    (h : Relation.ReflTransGen (RunStep ctx) a b) : run ctx a.1 a.2 = run ctx b.1 b.2 := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rename_i b c _
    obtain ⟨op, tail, token, hb, hread, hrun⟩ := hstep
    rw [ih, hb, run_cons_of_read _ hread, hrun]

/-- Along `RunStep` steps the opcode position plus the number of remaining
bytes does not grow: each step advances the position by one and consumes at
least one byte. -/
theorem opcodePosition_add_length_le_of_reflTransGen_runStep {ctx : Context}
    {a b : List UInt8 × ExecState} (h : Relation.ReflTransGen (RunStep ctx) a b) :
    b.2.opcodePosition + b.1.length ≤ a.2.opcodePosition + a.1.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rename_i b c _
    obtain ⟨op, tail, token, hb, hread, hrun⟩ := hstep
    have hp := Token.read_progress hread
    rw [step_pos hrun]
    rw [hb] at ih
    omega

/-- A state reached by `RunStep` steps from the start of a script, run from
its initial state, with a token still to execute (`op :: tail` remaining),
has an opcode position below the script length. -/
theorem opcodePosition_lt_of_reflTransGen_runStep {ctx : Context} {script : List UInt8}
    {stack : List (List UInt8)} {validationWeight : Int} {op : UInt8} {tail : List UInt8}
    {s : ExecState}
    (h : Relation.ReflTransGen (RunStep ctx) (script, ExecState.initial stack validationWeight)
      (op :: tail, s)) :
    s.opcodePosition < script.length := by
  have := opcodePosition_add_length_le_of_reflTransGen_runStep h
  simp only [ExecState.initial, List.length_cons] at this
  omega

/-- For a script shorter than `2 ^ 32` bytes, a state reached by `RunStep`
steps from its start with a token still to execute has an opcode position
that `UInt32.ofNat` converts exactly. -/
theorem toNat_ofNat_opcodePosition_of_reflTransGen_runStep {ctx : Context}
    {script : List UInt8} {stack : List (List UInt8)} {validationWeight : Int} {op : UInt8}
    {tail : List UInt8} {s : ExecState}
    (h : Relation.ReflTransGen (RunStep ctx) (script, ExecState.initial stack validationWeight)
      (op :: tail, s))
    (hlen : script.length < 2 ^ 32) :
    (UInt32.ofNat s.opcodePosition).toNat = s.opcodePosition := by
  have := opcodePosition_lt_of_reflTransGen_runStep h
  exact UInt32.toNat_ofNat_of_lt' (by simp only [UInt32.size]; omega)

/-- In an executing tapscript branch, a successful step on an
`OP_CODESEPARATOR` token (opcode `0xab`) records, as the last executed code
separator, the byte offset after it and `UInt32.ofNat` of the opcode
position of the state the step starts from. -/
theorem step_codeSeparator_tapscript {ctx : Context} {token : Token} {nextByte : Nat}
    {s s' : ExecState} (hv : ctx.sigVersion = .tapscript) (hop : token.opcode = 0xab)
    (hexec : s.conditions.all id = true) (h : step ctx token nextByte s = .ok s') :
    s'.codeSeparator =
      some (CodeSeparator.executed nextByte (UInt32.ofNat s.opcodePosition) true) := by
  have hsize : token.data.length ≤ 520 := by
    by_contra hbig
    simp [step, dispatch, show 520 < token.data.length by omega, bind, Except.bind] at h
  rw [step_tapscript_exec hv hexec hsize (by rw [hop]; rfl), hop] at h
  simp only [show Opcode.ofByte 0xab = .codeSeparator from rfl, execute, hv, decide_true, bind,
    Except.bind, checkStackSize] at h
  split_ifs at h
  cases h
  rfl

end Interpreter

end BtcLean.Script
