import BtcLean.Impl.ISA.Spend.Constants

/-!
  # Disabled first opcode at the selected input

  Base Script rejects disabled opcodes before inspecting the stack
  or executing the remaining instructions.

  Checked claims:
  * A disabled first opcode fails with disabledOpcode on any initial stack
    when the script fits within the size limit.
  * With an empty unlocking script, this condition on the locking
    script rejects the selected input for every witness and flag set.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {op : UInt8} {tail : List UInt8}

/-- Every disabled opcode is above OP_16 and counts toward the operation limit. -/
theorem disabled_counted (bad : (Opcode.ofByte op).isDisabled = true) : 96 < op.toNat := by
  have h := (Opcode.ofByte_isDisabled op).mp bad
  simp only [Opcode.disabledBytes, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-- The base interpreter fails on a disabled first opcode before
executing any instruction or testing the stack. -/
theorem eval_disabled (flags : Flags) (checker : SignatureChecker) (stack : List (List UInt8))
    (bad : (Opcode.ofByte op).isDisabled = true) (size : (op :: tail).length ≤ 10000) :
    eval flags .base checker 0 (op :: tail) stack = .error .disabledOpcode := by
  have high := disabled_counted bad
  have fits : ¬ 10000 < (op :: tail).length := Nat.not_lt_of_le size
  rw [eval, evalState, ite_eq_right (by simp only [SigVersion.isPreTapscript,
    fits, decide_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]),
    run_cons_of_read _ (Token.read_of_lt (op := op) (by omega) tail)]
  simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, ExecState.initial,
    bind, Except.bind, high, bad, Except.map]

/-- A disabled first opcode in the locking script follows a successful
empty unlocking script and rejects before witness processing. -/
theorem verifyScript_disabled (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (bad : (Opcode.ofByte op).isDisabled = true)
    (size : (op :: tail).length ≤ 10000) :
    verifyScript flags ctx [] (op :: tail) witness = .error (.script .disabledOpcode) := by
  simp only [verifyScript, verifyLegacyStacks, eval_nil, eval_disabled flags _ _ bad size]
  rfl

/-- When the unlocking script is empty and the locking script begins
with a disabled opcode within the size limit, scriptCheck returns false. -/
theorem scriptCheck_disabled (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (bad : (Opcode.ofByte op).isDisabled = true) (size : (op :: tail).length ≤ 10000) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_disabled flags _ _ bad size]
  rfl

end BtcLean.Impl.ISA.Spend
