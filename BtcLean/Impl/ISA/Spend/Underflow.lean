import BtcLean.Impl.ISA.Spend.Constants

/-!
  # Base Script operations that require a main stack item

  Checked claims:
  * Each listed byte fails on the initial empty stack before the
    interpreter can inspect the suffix.
  * This failure rejects the selected input after an empty unlocking
    script for every flag set and witness.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {op : UInt8} {tail : List UInt8}

/-- Stack, comparison, arithmetic, hash and signature operations
whose first action requires a nonempty main stack. -/
def stackUsers : List UInt8 :=
  [105, 107, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123,
    124, 125, 130, 135, 136, 139, 140, 143, 144, 145, 146, 147, 148, 154, 155, 156,
    157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 172, 173]

/-- Each listed byte occupies one byte and avoids the separator policy check. -/
theorem stackUser_range (bad : op ∈ stackUsers) : 78 < op.toNat ∧ op.toNat ≠ 171 := by
  have all : ∀ i < 256, UInt8.ofNat i ∈ stackUsers → 78 < i ∧ i ≠ 171 := by decide +kernel
  exact all op.toNat op.toNat_lt (by simpa only [UInt8.ofNat_toNat])

/-- An initial operation requiring a main stack item fails before
any signature check, hash or arithmetic is evaluated. -/
theorem step_underflow (flags : Flags) (checker : SignatureChecker) (script : List UInt8)
    (nextByte : Nat) (bad : op ∈ stackUsers) :
    step ⟨flags, .base, checker, script⟩ ⟨op, []⟩ nextByte
      (ExecState.initial [] 0) = .error .invalidStackOperation := by
  simp only [stackUsers, List.mem_cons, List.not_mem_nil, or_false] at bad
  repeat' first | rfl | (rcases bad with rfl | bad)

/-- When the main stack is initially empty, each listed opcode
fails before evaluation of any later instruction. -/
theorem eval_underflow (flags : Flags) (checker : SignatureChecker)
    (bad : op ∈ stackUsers) (size : (op :: tail).length ≤ 10000) :
    eval flags .base checker 0 (op :: tail) [] = .error .invalidStackOperation := by
  have fits : ¬ 10000 < (op :: tail).length := Nat.not_lt_of_le size
  rw [eval, evalState, ite_eq_right (by simp only [SigVersion.isPreTapscript,
    fits, decide_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]),
    run_cons_of_read _ (Token.read_of_lt (op := op) (stackUser_range bad).1 tail),
    step_underflow _ _ _ _ bad]
  rfl

/-- If the first locking operation needs a main stack item after
an empty unlocking script, verification fails before witness processing. -/
theorem verifyScript_underflow (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (bad : op ∈ stackUsers)
    (size : (op :: tail).length ≤ 10000) :
    verifyScript flags ctx [] (op :: tail) witness = .error (.script .invalidStackOperation) := by
  simp only [verifyScript, verifyLegacyStacks, eval_nil, eval_underflow flags _ bad size]
  rfl

/-- When the unlocking script is empty and the locking script begins
with one of the listed operations within the size limit, scriptCheck returns false. -/
theorem scriptCheck_underflow (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (bad : op ∈ stackUsers) (size : (op :: tail).length ≤ 10000) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_underflow flags _ _ bad size]
  rfl

end BtcLean.Impl.ISA.Spend
