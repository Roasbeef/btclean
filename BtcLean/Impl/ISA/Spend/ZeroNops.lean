import BtcLean.Impl.ISA.Spend.Constants

/-!
  # An integer followed by a bounded sequence of OP_NOPs

  OP_0 pushes the empty byte string. OP_1 through OP_16 push a
  single byte. Each OP_NOP increments the operation count without
  changing the stack.

  Checked claims:
  * Up to 201 OP_NOPs leave the independent base evaluator with
    exactly one empty element after OP_0 or one encoded number
    after OP_1 through OP_16.
  * With an empty selected scriptSig, OP_0 and up to 201 OP_NOPs
    fail for every choice of flags and witness.
  * The 202nd OP_NOP fails the operation limit check before either
    the truth check or any witness test, for both kinds of push.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

private def afterNops (item : List UInt8) (n : Nat) : ExecState :=
  { ExecState.initial [item] 0 with opCount := n, opcodePosition := n + 1 }

private theorem runNops (ctx : Context) (base : ctx.sigVersion = .base)
    (item : List UInt8) (n k : Nat) (bound : k ≤ 201) :
    Interpreter.run ctx (List.replicate n 97) (afterNops item k) =
      if k + n ≤ 201 then .ok (afterNops item (k + n)) else .error .opCount := by
  induction n generalizing k with
  | zero => rw [List.replicate_zero, run_nil, Nat.add_zero, ite_eq_left bound]; rfl
  | succ n ih =>
    have nop : Token.read 97 (List.replicate n 97) =
        some (⟨97, []⟩, List.replicate n 97) := rfl
    have kind : Opcode.ofByte 97 = .nop := by decide
    rw [List.replicate_succ, run_cons_of_read _ nop]
    by_cases room : k + 1 ≤ 201
    · have stepNop (nextByte : Nat) :
          step ctx ⟨97, []⟩ nextByte (afterNops item k) = .ok (afterNops item (k + 1)) := by
        simp [step, dispatch, countOpcode, base, SigVersion.isPreTapscript, kind,
          Opcode.isDisabled, execute, afterNops, ExecState.initial, bind, Except.bind,
          checkStackSize,
          show ¬ 201 < k + 1 by omega]
      rw [stepNop, show k + n.succ = k + 1 + n by omega]
      exact ih (k + 1) room
    have fail (nextByte : Nat) :
        step ctx ⟨97, []⟩ nextByte (afterNops item k) = .error .opCount := by
      simp [step, dispatch, countOpcode, base, SigVersion.isPreTapscript,
        afterNops, bind, Except.bind, show 201 < k + 1 by omega]
    rw [fail, ite_eq_right (by omega)]

private theorem pushNumber {op : UInt8} {n : Nat}
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ctx : Context) (base : ctx.sigVersion = .base) (nextByte : Nat) :
    step ctx ⟨op, []⟩ nextByte (ExecState.initial [] 0) =
      .ok (afterNops (ScriptNum.encode n) 0) := by
  have kind : Opcode.ofByte op = .pushNumber n := by
    rw [Opcode.ofByte_of_smallNumber (by omega) (by omega)]
    congr 1
    omega
  simp [step, dispatch, countOpcode, base, SigVersion.isPreTapscript, kind, Opcode.isDisabled,
    execute, push, afterNops, ExecState.initial, bind, Except.bind, checkStackSize,
    show ¬ 96 < op.toNat by omega]

/-- OP_0 and at most 201 OP_NOPs leave one empty element. -/
theorem eval_zeroNops (flags : Flags) (checker : SignatureChecker) {n : Nat} (bound : n ≤ 201) :
    eval flags .base checker 0 (0 :: List.replicate n 97) [] = .ok [[]] := by
  have zero : Token.read 0 (List.replicate n 97) = some (⟨0, []⟩, List.replicate n 97) := rfl
  have size : ¬ (SigVersion.base.isPreTapscript &&
      10000 < (0 :: List.replicate n 97 : List UInt8).length) = true := by
    simp [SigVersion.isPreTapscript]
    omega
  rw [eval, evalState, ite_eq_right size, run_cons_of_read _ zero,
    step_push (by decide) (by decide) rfl (by decide)]
  change (Interpreter.run _ (List.replicate n 97) (afterNops [] 0)).map _ = _
  rw [runNops _ rfl [] _ _ (by decide), ite_eq_left (by omega)]
  rfl

/-- At most 201 OP_NOPs after OP_1 through OP_16 preserve exactly
the singleton stack containing the encoded number. -/
theorem eval_numberSuffix (flags : Flags) (checker : SignatureChecker) {op : UInt8}
    {count n : Nat} (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16)
    (opcode : op.toNat = 80 + n) :
    eval flags .base checker 0 (op :: List.replicate count 97) [] = .ok [ScriptNum.encode n] := by
  have size : ¬ (SigVersion.base.isPreTapscript &&
      10000 < (op :: List.replicate count 97).length) = true := by
    simp [SigVersion.isPreTapscript]
    omega
  have token := Token.read_of_lt (op := op) (by omega) (List.replicate count 97)
  rw [eval, evalState, ite_eq_right size, run_cons_of_read _ token,
    pushNumber pos bound opcode _ rfl]
  change (Interpreter.run _ _ (afterNops (ScriptNum.encode n) 0)).map _ = _
  rw [runNops _ rfl _ _ _ (by decide), ite_eq_left (by omega)]
  rfl

/-- The empty element from OP_0 is false even after up to 201 OP_NOPs. -/
theorem verifyScript_zeroNops (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8))
    {n : Nat} (bound : n ≤ 201) :
    verifyScript flags ctx [] (0 :: List.replicate n 97) witness = .error .evalFalse := by
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil, eval_zeroNops _ _ bound]
  rfl

/-- With an empty selected scriptSig, spending an output containing
OP_0 followed by at most 201 OP_NOPs fails. -/
theorem scriptCheck_zeroNops (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {n : Nat} (bound : n ≤ 201)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate n 97) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk, verifyScript_zeroNops _ _ _ bound]
  rfl

/-- The 202nd OP_NOP after OP_0 fails the operation limit check
before the interpreter can test the empty stack item. -/
theorem eval_zeroOverLimit (flags : Flags) (checker : SignatureChecker) :
    eval flags .base checker 0 (0 :: List.replicate 202 97) [] = .error .opCount := by
  have zero : Token.read 0 (List.replicate 202 97) = some (⟨0, []⟩, List.replicate 202 97) := rfl
  rw [eval, evalState, ite_eq_right (by rw [List.length_cons, List.length_replicate]; decide),
    run_cons_of_read _ zero, step_push (by decide) (by decide) rfl (by decide)]
  change (Interpreter.run _ (List.replicate 202 97) (afterNops [] 0)).map _ = _
  rw [runNops _ rfl [] _ _ (by decide), ite_eq_right (by decide)]
  rfl

/-- The 202nd OP_NOP after OP_1 through OP_16 also fails the operation
limit check, despite the truth of the item on the stack. -/
theorem eval_numberOverLimit (flags : Flags) (checker : SignatureChecker) {op : UInt8}
    {n : Nat} (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    eval flags .base checker 0 (op :: List.replicate 202 97) [] = .error .opCount := by
  have token := Token.read_of_lt (op := op) (by omega) (List.replicate 202 97)
  rw [eval, evalState, ite_eq_right (by rw [List.length_cons, List.length_replicate]; decide),
    run_cons_of_read _ token, pushNumber pos bound opcode _ rfl]
  change (Interpreter.run _ _ (afterNops (ScriptNum.encode n) 0)).map _ = _
  rw [runNops _ rfl _ _ _ (by decide), ite_eq_right (by decide)]
  rfl

/-- A locking script of OP_0 followed by 202 OP_NOPs fails the
operation limit check regardless of flags and witness. -/
theorem verifyScript_zeroOverLimit (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) :
    verifyScript flags ctx [] (0 :: List.replicate 202 97) witness =
      .error (.script .opCount) := by
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil, eval_zeroOverLimit _ _]
  rfl

/-- With an empty selected scriptSig, spending an output containing
OP_0 followed by 202 OP_NOPs fails. -/
theorem scriptCheck_zeroOverLimit (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate 202 97) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk, verifyScript_zeroOverLimit _ _ _]
  rfl

/-- A positive constant followed by 202 OP_NOPs fails the
operation limit check regardless of flags and witness. -/
theorem verifyScript_numberOverLimit (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8))
    {op : UInt8} {n : Nat} (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    verifyScript flags ctx [] (op :: List.replicate 202 97) witness =
      .error (.script .opCount) := by
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil,
    eval_numberOverLimit _ _ pos bound opcode]
  rfl

/-- With an empty selected scriptSig, spending an output containing
OP_1 through OP_16 followed by 202 OP_NOPs fails. -/
theorem scriptCheck_numberOverLimit (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {op : UInt8} {n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate 202 97)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_numberOverLimit _ _ _ pos bound opcode]
  rfl

end BtcLean.Impl.ISA.Spend
