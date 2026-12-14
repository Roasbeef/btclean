import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # The first excess item in a sequence of data pushes

  Each push has legal length and adds one item to the main stack.
  The interpreter checks the combined depth after each operation.
  The 1,001st push from an empty stack fails at that check.

  Checked claims:
  * A push onto a full stack fails with stackSize.
  * A complete 1,001-push locking script within 10,000 bytes fails
    with stackSize before the final Boolean or witness test.
  * Its selected input with an empty scriptSig fails scriptCheck.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {bytes : List UInt8} {tokens : List Token}

/-- An executing push of at most 520 bytes exceeds the combined
stack limit when the two stacks already contain 1,000 items. -/
theorem step_pushFull {ctx : Context} {token : Token} {nextByte : Nat} {s : ExecState}
    (op : token.opcode.toNat ≤ 78) (size : token.data.length ≤ 520)
    (active : s.conditions.all id = true)
    (full : s.stack.length + s.altStack.length = 1000) :
    step ctx token nextByte s = .error .stackSize := by
  have count : countOpcode ctx token.opcode s = .ok s := by
    simp [countOpcode, show ¬ 0x60 < token.opcode.toNat by omega]
  have excess : 1000 < s.stack.length + 1 + s.altStack.length := by omega
  simp [step, dispatch, show ¬ 520 < token.data.length by omega, count,
    Opcode.ofByte_of_le op, Opcode.isDisabled, active, execute, push, bind, Except.bind,
    checkStackSize, excess]

/-- A sequence that would take the active stacks exactly one item
past their limit fails while executing its final push. -/
theorem PushSequence.runOverLimit (seq : PushSequence bytes tokens) (ctx : Context)
    (s : ExecState) (active : s.conditions = [])
    (initial : s.stack.length + s.altStack.length ≤ 1000)
    (depth : s.stack.length + s.altStack.length + tokens.length = 1001) :
    Interpreter.run ctx bytes s = .error .stackSize := by
  induction tokens generalizing bytes s with
  | nil =>
    rw [List.length_nil] at depth
    omega
  | cons token tokens ih =>
    cases bytes with
    | nil => exact absurd (seq.nil_iff.mp rfl) (by simp)
    | cons op suffix =>
      obtain ⟨_, _, _, eq, parse, pos, bound, more⟩ := seq.read
      cases eq
      rw [List.length_cons] at depth
      rw [run_cons_of_read _ parse]
      by_cases full : s.stack.length + s.altStack.length = 1000
      · rw [step_pushFull (pushBounds parse pos).2 bound (by simp [active]) full]
      rw [step_push (pushBounds parse pos).2 bound (by simp [active]) (by omega)]
      dsimp only
      apply ih more
      · exact active
      all_goals
        simp only [List.length_cons]
        omega

/-- Running 1,001 nonempty pushes from an empty base stack in a
script of legal byte length fails with the stack-size error. -/
theorem eval_pushSequenceOverLimit (flags : Flags) (checker : SignatureChecker)
    (seq : PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length = 1001) :
    eval flags .base checker 0 bytes [] = .error .stackSize := by
  simp only [eval, evalState]
  rw [ite_eq_right (by simp; omega), seq.runOverLimit _ _ rfl (by decide)
    (by simpa [ExecState.initial] using depth)]
  rfl

/-- With an empty unlocking script the first excess locking push
fails before checking the last Boolean value or the witness. -/
theorem verifyScript_pushSequenceOverLimit (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (seq : PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length = 1001) :
    verifyScript flags ctx [] bytes witness = .error (.script .stackSize) := by
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil,
    eval_pushSequenceOverLimit flags _ seq size depth]
  rfl

/-- The selected input with empty scriptSig fails under any flags
when its locking script contains exactly 1,001 nonempty data pushes. -/
theorem scriptCheck_pushSequenceOverLimit (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length = 1001) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_pushSequenceOverLimit flags _ _ seq size depth]
  rfl

end BtcLean.Impl.ISA.Spend
