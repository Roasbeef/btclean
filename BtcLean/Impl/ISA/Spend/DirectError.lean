import BtcLean.Impl.ISA.Spend.Constants

/-!
  # Immediate base Script errors in either script

  Both scripts start in base mode. If the unlocking script is
  empty, the locking script starts with the same empty stack.

  Checked claims:
  * OP_RETURN reports opReturn, and OP_CHECKSIGADD reports
    badOpcode in base mode, regardless of the remaining bytes.
  * Either error rejects the selected input at the first nonempty
    script for any witness.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {op : UInt8} {tail : List UInt8} {code : Nat}

/-- Base Script rejects OP_RETURN and OP_CHECKSIGADD before
reading the next instruction or consulting the signature checker. -/
theorem eval_direct (flags : Flags) (checker : SignatureChecker) (stack : List (List UInt8))
    (bad : (op = 106 ∧ code = 3) ∨ (op = 186 ∧ code = 15))
    (size : (op :: tail).length ≤ 10000) :
    eval flags .base checker 0 (op :: tail) stack =
      .error (if code = 3 then .opReturn else .badOpcode) := by
  have high : 78 < op.toNat := by rcases bad with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have fits : ¬ 10000 < (op :: tail).length := Nat.not_lt_of_le size
  rw [eval, evalState, ite_eq_right (by simp only [SigVersion.isPreTapscript,
    fits, decide_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]),
    run_cons_of_read _ (Token.read_of_lt (op := op) high tail)]
  rcases bad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- If the first nonempty script starts with OP_RETURN or
OP_CHECKSIGADD, the selected input fails for every witness. -/
theorem scriptCheck_direct (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (place : input.scriptSig.code.val = op :: tail ∨
      (input.scriptSig.code.val = [] ∧ coin.output.scriptPubKey.code.val = op :: tail))
    (bad : (op = 106 ∧ code = 3) ∨ (op = 186 ∧ code = 15))
    (size : (op :: tail).length ≤ 10000) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent]
  rcases place with sig | ⟨sig, pk⟩
  · simp only [sig, verifyScript, verifyLegacyStacks, eval_direct flags _ _ bad size]
    rfl
  simp only [sig, pk, verifyScript, verifyLegacyStacks, eval_nil, eval_direct flags _ _ bad size]
  rfl

end BtcLean.Impl.ISA.Spend
