import BtcLean.Impl.ISA.Spend.Constants

/-!
  # Invalid and VERIF bytes at the start of base Script

  The initial branch is active. OP_VERIF and OP_VERNOTIF therefore
  fail alongside the reserved and undefined bytes. The operation
  count starts at zero even when the first byte is counted.

  Checked claims:
  * The six named bytes and all bytes from 187 to 255 decode to
    invalid or verIf in the independent interpreter.
  * The selected input fails for every suffix within the size limit
    when the unlocking script is empty.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {op : UInt8} {tail : List UInt8}

/-- OP_RESERVED, OP_VER, OP_VERIF, OP_VERNOTIF, OP_RESERVED1,
OP_RESERVED2 and the undefined bytes above OP_CHECKSIGADD. -/
def InvalidOrVerIf (op : UInt8) : Prop :=
  op.toNat ∈ [80, 98, 101, 102, 137, 138] ∨ 187 ≤ op.toNat

/-- These bytes are all one-byte tokens that fail when executed
in an active base script. -/
theorem InvalidOrVerIf.decode (bad : InvalidOrVerIf op) :
    78 < op.toNat ∧ op.toNat ≠ 171 ∧
      (Opcode.ofByte op = .invalid ∨ Opcode.ofByte op = .verIf) := by
  have all : ∀ i < 256, i ∈ [80, 98, 101, 102, 137, 138] ∨ 187 ≤ i →
      78 < i ∧ i ≠ 171 ∧ (Opcode.ofByte (UInt8.ofNat i) = .invalid ∨
        Opcode.ofByte (UInt8.ofNat i) = .verIf) := by decide +kernel
  simpa only [UInt8.ofNat_toNat] using all op.toNat op.toNat_lt bad

/-- An invalid or VERIF first byte produces the bad opcode error
independently of the initial stack and the remaining instructions. -/
theorem eval_invalid (flags : Flags) (checker : SignatureChecker) (stack : List (List UInt8))
    (bad : InvalidOrVerIf op) (size : (op :: tail).length ≤ 10000) :
    eval flags .base checker 0 (op :: tail) stack = .error .badOpcode := by
  have fits : ¬ 10000 < (op :: tail).length := Nat.not_lt_of_le size
  rw [eval, evalState, ite_eq_right (by simp only [SigVersion.isPreTapscript,
    fits, decide_false, Bool.and_false, Bool.false_eq_true, not_false_eq_true]),
    run_cons_of_read _ (Token.read_of_lt (op := op) bad.decode.1 tail)]
  rcases bad.decode.2.2 with h | h <;> by_cases high : 96 < op.toNat <;>
    simp [step, dispatch, countOpcode, SigVersion.isPreTapscript, ExecState.initial,
      bind, Except.bind, high, h, Opcode.isDisabled, execute, conditional, Except.map]

/-- An invalid or VERIF first byte in the locking script follows a successful
empty unlocking script and rejects before witness processing. -/
theorem verifyScript_invalid (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (bad : InvalidOrVerIf op)
    (size : (op :: tail).length ≤ 10000) :
    verifyScript flags ctx [] (op :: tail) witness = .error (.script .badOpcode) := by
  simp only [verifyScript, verifyLegacyStacks, eval_nil, eval_invalid flags _ _ bad size]
  rfl

/-- When the unlocking script is empty and the locking script begins
with an invalid or VERIF byte within the size limit, scriptCheck returns false. -/
theorem scriptCheck_invalid (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (bad : InvalidOrVerIf op) (size : (op :: tail).length ≤ 10000) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_invalid flags _ _ bad size]
  rfl

end BtcLean.Impl.ISA.Spend
