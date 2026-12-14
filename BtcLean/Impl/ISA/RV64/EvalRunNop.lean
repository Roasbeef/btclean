import BtcLean.Impl.ISA.RV64.EvalRunCursor

/-!
  # A single checked RV64 loop for success and both reader errors

  Each iteration uses the current suffix. A malformed push can end
  the loop even at the operation limit. The last successful OP_NOP
  reaches its own stack check and return.

  Checked claims:
  * Each successful Script step reestablishes the cursor relation.
  * The linked interpreter implements all four local obligations of
    the shared loop rule on the indicated domain.
  * The machine reports success, status 15 for a malformed push
    or six for an excess operation, and restores the caller.
  * On success the abstract stack is unchanged. The two depth
    bounds are independent because the loop never reads payloads.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState ScriptError)
open BtcLean.Impl.ISA.Spend (nopState)

set_option maxRecDepth 8192

variable {p : Permissions} {r : Nat → Word} {m : Memory} {k : Nat}
  {base sp guard canary data stop : Word} {bytes tail : List UInt8}
  {stack : List (List UInt8)} {op : UInt8} {s : State}

/-- Success preserves the abstract stack, clears the status and bounds
machine writes. Failures distinguish a bad token from an excess operation. -/
def NopResult (r : Nat → Word) (m : Memory) (sp : Word) (stack : List (List UInt8)) :
    Except ScriptError ExecState → State → Prop
  | .ok state, t => state.stack = stack ∧ Unchanged r m sp t
  | .error .badOpcode, t => Failed 15 r m sp t
  | .error .opCount, t => OverCount r m sp t
  | .error _, _ => False

/-- At a legal OP_NOP, the checked machine reaches the next reader
or, at the last byte, the final OP_NOP count and return sequence. -/
theorem advanceNopCursor {saved : Memory}
    (prog : Program p m base sp guard canary r data stop bytes)
    (env : NopInputs p m r base sp)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length)
    (shape : bytes = List.replicate k 97 ++ 97 :: tail) (room : k < 201)
    (run : CheckedTrace p ⟨base, r, m⟩ s)
    (waiting : Waiting base sp (data + word k) stop k k r s)
    (frame : AfterRead r m s.mem sp) (exit : ExitFrame p saved s.mem base sp guard canary r) :
    ∃ t, CheckedTrace p s t ∧ NopCursor p m r base sp guard canary data stop bytes stack tail
      (nopState stack (k + 1) (k + 1)) t := by
  obtain ⟨u, path, decoded, kept, out⟩ :=
    readNopCursor prog apart readable run waiting frame exit shape (by decide)
  have more : bytes = List.replicate (k + 1) 97 ++ tail := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append, shape]
  have add : data + word k + 1 = data + word (k + 1) := by
    rw [BitVec.add_assoc, word, word, BitVec.ofNat_add]
    rfl
  cases tail with
  | nil =>
    refine ⟨u, path, k + 1, more, rfl, room, run.trans path, kept, saved, out,
      k, rfl, ?_, decoded⟩
    have distance := prog.view.distance
    rw [more, List.append_nil, List.length_replicate] at distance
    rw [add, ← distance, BitVec.add_comm, BitVec.sub_add_cancel]
  | cons op rest =>
    have suffix : bytes.drop (k + 1) = op :: rest := by
      rw [more]
      exact List.drop_left' (by simp)
    have view := prog.view.drop (k := k + 1) (by simp [more])
    rw [suffix] at view
    obtain ⟨v, loop, next, after, final⟩ :=
      repeatNop env prog.ready.safe prog.write decoded kept out room (by omega)
        (by rw [add]; exact view.live)
    rw [add] at next
    exact ⟨v, path.trans loop, k + 1, more, rfl, room, run.trans (path.trans loop),
      after, saved, final, next⟩

/-- The original checked reader and handler implement each local
transition of the base interpreter, including both kinds of failure. -/
theorem checkedNopLoop (ctx : Context) (version : ctx.sigVersion = .base)
    (depth : stack.length ≤ 1000)
    (prog : Program p m base sp guard canary r data stop bytes)
    (env : NopInputs p m r base sp)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length) (program : NopProgram bytes) :
    Spend.RunLoop ctx (CheckedStep p) (CheckedStep p)
      (fun t => ∃ n, fetch t = some (.jalr 0 1 0, n))
      (NopCursor p m r base sp guard canary data stop bytes stack) (NopResult r m sp stack) := by
  constructor
  · rintro _ t ⟨k, _, rfl, limit, _, frame, saved, exit, last⟩
    obtain ⟨i, rfl, endPtr, decoded⟩ := last
    obtain ⟨a, b, path, ret, step, done⟩ :=
      finishNop env prog.ready.safe prog.write decoded frame exit limit endPtr
    exact ⟨a, b, path, ret, step, rfl, done⟩
  · rintro op tail _ t ⟨k, shape, rfl, _, run, frame, saved, exit, waiting⟩ bad
    have suffix : bytes.drop k = op :: tail := by
      rw [shape]
      exact List.drop_left' (by simp)
    obtain ⟨reader, atEnd, view⟩ := readerAt prog apart readable run frame exit suffix
    have fits : k + (op :: tail).length ≤ bytes.length := by simp [shape]
    exact returns_malformedAt prog waiting frame reader atEnd view exit
      (prog.script.1.field _ _ fits) (readable.field _ _ fits) bad
  · rintro op tail _ t token rest err ⟨k, shape, rfl, limit, run, frame, saved, exit, waiting⟩
      read failed
    rcases program.action ctx version depth shape limit read (ctx.script.length - rest.length)
      with ⟨_, _, _, ok⟩ | ⟨rfl, high, over⟩
    · rw [ok] at failed
      contradiction
    rw [over] at failed
    cases failed
    obtain ⟨u, path, decoded, kept, out⟩ :=
      readNopCursor prog apart readable run waiting frame exit shape high
    exact Returns.prepend path (failCount prog decoded kept out high)
  · rintro pending _ t rest next ⟨k, shape, rfl, limit, run, frame, saved, exit, waiting⟩
      ⟨op, tail, token, eq, read, success⟩
    dsimp only at eq read success
    subst pending
    rcases program.action ctx version depth shape limit read (ctx.script.length - rest.length)
      with ⟨room, rfl, rfl, ok⟩ | ⟨_, _, over⟩
    · rw [ok] at success
      cases success
      exact advanceNopCursor prog env apart readable shape room run waiting frame exit
    rw [over] at success
    contradiction

/-- For every represented nonempty script in the indicated domain,
the linked interpreter retires a checked return matching the base
evaluator's outcome. The abstract and machine stack depths each fit
within the stack limit. No payload correspondence is needed. -/
theorem returns_nopProgram (flags : Script.Flags) (checker : Script.SignatureChecker)
    (depth : stack.length ≤ 1000)
    (prog : Program p m base sp guard canary r data stop bytes)
    (env : NopInputs p m r base sp)
    (apart : DisjointRead (sp + -112) 112 (r 11) 32)
    (readable : Span p.readable data bytes.length) (small : bytes.length ≤ 10000)
    (nonempty : bytes ≠ []) (program : NopProgram bytes) :
    Returns p ⟨base, r, m⟩ (NopResult r m sp stack
      (Script.evalState flags .base checker 0 bytes stack)) := by
  cases bytes with
  | nil => contradiction
  | cons op tail =>
    obtain ⟨t, path, ⟨waiting, _⟩, frame, _, _, _, saved, exit⟩ := firstReader prog small
    have start : NopCursor p m r base sp guard canary data stop (op :: tail) stack
        (op :: tail) (Script.ExecState.initial stack 0) t :=
      ⟨0, rfl, rfl, by decide, path, frame, saved, exit,
        by change Waiting base sp (data + word 0) stop 0 0 r t
           rw [show data + word 0 = data from BitVec.add_zero _]
           exact waiting⟩
    have loop := checkedNopLoop ⟨flags, .base, checker, op :: tail⟩ rfl depth prog env
      apart readable program
    exact Returns.prepend path (loop.returns_evalState (fun _ => small) start)

end BtcLean.Impl.ISA.RV64.Eval
