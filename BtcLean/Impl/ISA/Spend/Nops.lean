import BtcLean.Impl.ISA.Spend.Constants

/-!
  # OP_NOP prefixes in the independent base Script evaluator

  Each OP_NOP counts toward the operation limit without changing
  the stack. The next constant advances the position alone.

  Checked claims:
  * Any legal prefix advances both counters by its length.
  * Any 202nd counted opcode fails before processing the rest of the script.
  * Up to 201 OP_NOPs before an integer from 1 to 16 produce the
    same stack as the integer alone.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {count : Nat} {stack : List (List UInt8)}

private def counted (stack : List (List UInt8)) (n : Nat) : ExecState :=
  { ExecState.initial stack 0 with opcodePosition := n, opCount := n }

private theorem runNop (flags : Flags) (checker : SignatureChecker) (script tail : List UInt8)
    (depth : stack.length ≤ 1000) (i : Nat) :
    run ⟨flags, .base, checker, script⟩ (97 :: tail) (counted stack i) =
      if i < 201 then run ⟨flags, .base, checker, script⟩ tail (counted stack (i + 1))
      else .error .opCount := by
  have token := Token.read_of_lt (op := 97) (by decide) tail
  rw [run_cons_of_read _ token]
  have op : Opcode.ofByte 97 = .nop := by decide
  by_cases h : i < 201
  · simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, op, Opcode.isDisabled,
      execute, counted, ExecState.initial, bind, Except.bind, checkStackSize, h,
      show ¬ 201 < i + 1 by omega, show ¬ 1000 < stack.length by omega]
  · simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, counted, ExecState.initial,
      bind, Except.bind, h, show 201 < i + 1 by omega]

private theorem runNops (flags : Flags) (checker : SignatureChecker) (script tail : List UInt8)
    (depth : stack.length ≤ 1000) (limit : count ≤ 201) :
    run ⟨flags, .base, checker, script⟩ (List.replicate count 97 ++ tail)
        (ExecState.initial stack 0) =
      run ⟨flags, .base, checker, script⟩ tail (counted stack count) := by
  induction count generalizing tail with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc, List.singleton_append, ih _ (by omega),
      runNop flags checker script tail depth n, ite_eq_left (by omega)]

/-- After 201 leading OP_NOPs in a base script within the byte limit,
any opcode above OP_16 fails with the count error before executing. -/
theorem eval_overCount (flags : Flags) (checker : SignatureChecker) (tail : List UInt8)
    {op : UInt8} (high : 96 < op.toNat)
    (depth : stack.length ≤ 1000) (size : 202 + tail.length ≤ 10000) :
    eval flags .base checker 0 (List.replicate 201 97 ++ op :: tail) stack =
      .error .opCount := by
  have fit : ¬ 10000 < (List.replicate 201 (97 : UInt8) ++ op :: tail).length := by
    rw [List.length_append, List.length_replicate, List.length_cons]
    omega
  rw [eval, evalState, ite_eq_right (by simp only [SigVersion.isPreTapscript,
    fit, decide_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]),
    runNops flags checker _ _ depth (by decide), run_cons_of_read _ (Token.read_of_lt
      (op := op) (by omega) tail)]
  simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, counted, ExecState.initial,
    bind, Except.bind, high, Except.map]

/-- Up to 201 OP_NOPs followed by OP_1 through OP_16 on an empty stack
produce exactly one item containing the encoded number. -/
theorem eval_positiveNops (flags : Flags) (checker : SignatureChecker) {op : UInt8} {n : Nat}
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    eval flags .base checker 0 (List.replicate count 97 ++ [op]) [] =
      .ok [ScriptNum.encode n] := by
  have fit : ¬ 10000 < (List.replicate count (97 : UInt8) ++ [op]).length := by
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  have token := Token.read_of_lt (op := op) (by omega) []
  have kind : Opcode.ofByte op = .pushNumber n := by
    rw [Opcode.ofByte_of_smallNumber (by omega) (by omega)]
    congr 1
    omega
  rw [eval, evalState, ite_eq_right (by simp only [SigVersion.isPreTapscript,
    fit, decide_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]),
    runNops flags checker _ _ (by decide) limit]
  simp [run_cons_of_read _ token, step, dispatch, countOpcode, SigVersion.isPreTapscript,
    kind, Opcode.isDisabled, execute, push, counted, ExecState.initial, bind, Except.bind,
    checkStackSize, run_nil, Except.map, show ¬ 96 < op.toNat by omega]

end BtcLean.Impl.ISA.Spend
