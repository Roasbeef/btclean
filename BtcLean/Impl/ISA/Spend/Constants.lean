import BtcLean.Script.Spend.ScriptCheck
import BtcLean.Script.Interpreter.Properties

/-!
  # Two one-byte locking scripts

  An empty unlocking script leaves no initial stack elements. OP_0 puts
  the empty byte string on the stack. OP_1 puts a byte with value one there.

  Checked claims:
  * OP_0 rejects for every witness.
  * OP_1 accepts unless witness checking forbids an unexpected witness.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- OP_0 leaves the empty byte string at the top of the stack and fails. -/
theorem verifyScript_zero (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8)) :
    verifyScript flags ctx [] [0] witness = .error .evalFalse := by
  have zero : eval flags .base (ctx.signatureChecker none none) 0 [0] [] = .ok [[]] :=
    Interpreter.eval_directPush (data := []) (by decide) (by decide)
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil, zero]
  rfl

/-- OP_1 succeeds unless the witness rule rejects a nonempty witness. -/
theorem verifyScript_one (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8)) :
    verifyScript flags ctx [] [0x51] witness =
      if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok () := by
  have one : eval flags .base (ctx.signatureChecker none none) 0 [0x51] [] = .ok [[1]] := by
    have token : Token.read 0x51 [] = some (⟨0x51, []⟩, []) := rfl
    have op : Opcode.ofByte 0x51 = .pushNumber 1 := rfl
    have enc : ScriptNum.encode 1 = [1] := by decide +kernel
    simp [eval, evalState, run_cons_of_read _ token, step, dispatch, countOpcode,
      SigVersion.isPreTapscript, op, Opcode.isDisabled, execute, push, enc, ExecState.initial,
      bind, Except.bind, checkStackSize, run_nil, Except.map]
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil, one]
  cases hw : flags.witness <;> cases hp : flags.p2sh <;> rfl

/-- Spending a one-byte OP_0 output with an empty scriptSig fails. -/
theorem scriptCheck_zero (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [0]) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk, verifyScript_zero]
  rfl

/-- Spending a one-byte OP_1 output with an empty scriptSig succeeds
unless a nonempty witness is present with witness checking enabled. -/
theorem scriptCheck_one (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [0x51]) :
    scriptCheck flags coins i tx = (!(flags.witness && !(tx.inputWitness i).isEmpty)) := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk, verifyScript_one]
  cases flags.witness <;> cases (tx.inputWitness i).isEmpty <;> rfl

end BtcLean.Impl.ISA.Spend
