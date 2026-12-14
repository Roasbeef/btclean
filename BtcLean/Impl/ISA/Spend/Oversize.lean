import BtcLean.Impl.ISA.Spend.Constants

/-!
  # Oversized first push at the selected input

  No witness or stack predicate can recover from an oversized payload
  at the first opcode of a base script.

  Checked claims:
  * An oversized first push fails with pushSize on any initial stack
    when the script fits within the size limit.
  * With an empty unlocking script, this condition on the locking
    script rejects the selected input for every witness and flag set.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {op : UInt8} {tail rest : List UInt8} {token : Token}

/-- The base interpreter fails on a decoded payload above the element
limit before processing any following bytes. -/
theorem eval_oversize (flags : Flags) (checker : SignatureChecker) (stack : List (List UInt8))
    (parse : Token.read op tail = some (token, rest))
    (large : 520 < token.data.length)
    (size : (op :: tail).length ≤ 10000) :
    eval flags .base checker 0 (op :: tail) stack = .error .pushSize := by
  have fits : ¬ 10000 < (op :: tail).length := Nat.not_lt_of_le size
  rw [eval, evalState, ite_eq_right (by simp only [SigVersion.isPreTapscript,
    fits, decide_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]),
    run_cons_of_read _ parse]
  simp [step, dispatch, large, bind, Except.bind, Except.map]

/-- An oversized first push in the locking script follows a successful
empty unlocking script and rejects before witness processing. -/
theorem verifyScript_oversize (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (parse : Token.read op tail = some (token, rest))
    (large : 520 < token.data.length)
    (size : (op :: tail).length ≤ 10000) :
    verifyScript flags ctx [] (op :: tail) witness = .error (.script .pushSize) := by
  simp only [verifyScript, verifyLegacyStacks, eval_nil, eval_oversize flags _ _ parse large size]
  rfl

/-- When the unlocking script is empty and the locking script begins
with an oversized push within the size limit, scriptCheck returns false. -/
theorem scriptCheck_oversize (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Token.read op tail = some (token, rest))
    (large : 520 < token.data.length) (size : (op :: tail).length ≤ 10000) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_oversize flags _ _ parse large size]
  rfl

end BtcLean.Impl.ISA.Spend
