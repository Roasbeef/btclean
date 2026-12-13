import BtcLean.Impl.ISA.Spend.Constants

/-!
  # Malformed first push at the selected input

  No witness or stack predicate can recover from a length or payload
  error on the first opcode of a base script.

  Checked claims:
  * A malformed first push fails with badOpcode on any initial stack
    when the script fits within the size limit.
  * With an empty unlocking script, this condition on the locking
    script rejects the selected input for every witness and flag set.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {op : UInt8} {tail : List UInt8}

/-- The base interpreter fails on an incomplete first token before
executing any instruction or testing the stack. -/
theorem eval_malformed (flags : Flags) (checker : SignatureChecker) (stack : List (List UInt8))
    (bad : Token.read op tail = none) (size : (op :: tail).length ≤ 10000) :
    eval flags .base checker 0 (op :: tail) stack = .error .badOpcode := by
  have fits : ¬ 10000 < (op :: tail).length := Nat.not_lt_of_le size
  rw [eval, evalState, ite_eq_right (by simp only [SigVersion.isPreTapscript,
    fits, decide_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]),
    run_cons_of_read_none _ bad]
  rfl

/-- A malformed first push in the locking script follows a successful
empty unlocking script and rejects before witness processing. -/
theorem verifyScript_malformed (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (bad : Token.read op tail = none)
    (size : (op :: tail).length ≤ 10000) :
    verifyScript flags ctx [] (op :: tail) witness = .error (.script .badOpcode) := by
  simp only [verifyScript, verifyLegacyStacks, eval_nil, eval_malformed flags _ _ bad size]
  rfl

/-- When the unlocking script is empty and the locking script begins
with a truncated token within the size limit, scriptCheck returns false. -/
theorem scriptCheck_malformed (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (bad : Token.read op tail = none) (size : (op :: tail).length ≤ 10000) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_malformed flags _ _ bad size]
  rfl

end BtcLean.Impl.ISA.Spend
