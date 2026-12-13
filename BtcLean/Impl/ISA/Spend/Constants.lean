import BtcLean.Script.Spend.ScriptCheck
import BtcLean.Script.Spend.Properties

/-!
  # One-byte locking scripts for integers from zero through sixteen

  An empty unlocking script leaves no initial stack elements. OP_0 puts
  the empty byte string on the stack. Each positive small integer takes
  one byte on the stack.

  Checked claims:
  * OP_0 rejects for every witness.
  * OP_1 through OP_16 accept unless a nonempty witness is unexpected.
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

/-- On an initially empty stack each OP_1 through OP_16 produces the
one-element stack containing the number's Script encoding. -/
theorem eval_positive (flags : Flags) (checker : SignatureChecker) {op : UInt8} {n : Nat}
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    eval flags .base checker 0 [op] [] = .ok [ScriptNum.encode n] := by
  have token := Token.read_of_lt (op := op) (by omega) []
  have kind : Opcode.ofByte op = .pushNumber n := by
    rw [Opcode.ofByte_of_smallNumber (by omega) (by omega)]
    congr 1
    omega
  simp [eval, evalState, run_cons_of_read _ token, step, dispatch, countOpcode,
    SigVersion.isPreTapscript, kind, Opcode.isDisabled, execute, push, ExecState.initial,
    bind, Except.bind, checkStackSize, run_nil, Except.map, show ¬ 96 < op.toNat by omega]

/-- A single OP_1 through OP_16 succeeds with an empty scriptSig
unless witness checking forbids an unexpected witness. -/
theorem verifyScript_positive (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8))
    {op : UInt8} {n : Nat} (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    verifyScript flags ctx [] [op] witness =
      if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok () := by
  have truth : castToBool (ScriptNum.encode n) = true := by
    interval_cases n <;> decide +kernel
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil,
    eval_positive flags _ pos bound opcode, truth, ↓reduceIte]
  cases hw : flags.witness <;> cases hp : flags.p2sh <;> rfl

/-- OP_1 succeeds unless the witness rule rejects a nonempty witness. -/
theorem verifyScript_one (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8)) :
    verifyScript flags ctx [] [0x51] witness =
      if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok () := by
  exact verifyScript_positive flags ctx witness (n := 1) (by decide) (by decide) rfl

/-- Spending a one-byte OP_0 output with an empty scriptSig fails. -/
theorem scriptCheck_zero (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [0]) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk, verifyScript_zero]
  rfl

/-- For the selected coin and empty scriptSig a single OP_1 through
OP_16 succeeds unless a nonempty witness is unexpected. -/
theorem scriptCheck_positive (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {op : UInt8} {n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    scriptCheck flags coins i tx = (!(flags.witness && !(tx.inputWitness i).isEmpty)) := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_positive flags _ _ pos bound opcode]
  cases flags.witness <;> cases (tx.inputWitness i).isEmpty <;> rfl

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
