import BtcLean.Impl.ISA.Spend.Constants

/-!
  # The OP_0 OP_NOP locking script

  OP_0 pushes the empty byte string. OP_NOP counts as one operation
  without changing the stack.

  Checked claims:
  * The independent base evaluator leaves a single empty element.
  * For an empty selected scriptSig the input fails for all flags
    and witnesses.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- OP_0 OP_NOP leaves one empty element on the main stack. -/
theorem eval_zeroNop (flags : Flags) (checker : SignatureChecker) :
    eval flags .base checker 0 [0, 97] [] = .ok [[]] := by
  have zero : Token.read 0 [97] = some (⟨0, []⟩, [97]) := rfl
  have nop : Token.read 97 [] = some (⟨97, []⟩, []) := rfl
  have kind : Opcode.ofByte 97 = .nop := by decide
  rw [eval, evalState, ite_eq_right (by decide), run_cons_of_read _ zero,
    step_push (by decide) (by decide) rfl (by decide)]
  simp [run_cons_of_read _ nop, step, dispatch, countOpcode, SigVersion.isPreTapscript,
    kind, Opcode.isDisabled, execute, ExecState.initial, bind, Except.bind, checkStackSize,
    run_nil, Except.map]

/-- OP_0 OP_NOP fails before a witness can affect the result. -/
theorem verifyScript_zeroNop (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8)) :
    verifyScript flags ctx [] [0, 97] witness = .error .evalFalse := by
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil, eval_zeroNop]
  rfl

/-- Spending an OP_0 OP_NOP output with an empty scriptSig fails. -/
theorem scriptCheck_zeroNop (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [0, 97]) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk, verifyScript_zeroNop]
  rfl

end BtcLean.Impl.ISA.Spend
