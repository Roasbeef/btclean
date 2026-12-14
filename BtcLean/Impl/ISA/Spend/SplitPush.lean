import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # The main stack across the two base scripts

  The unlocking and locking scripts each start a fresh evaluation.
  The main stack crosses that boundary. Each script has its own
  10,000-byte limit, while the 1,000-item bound applies to the
  combined stack.

  Checked claims:
  * A singleton push consumes every byte of the script.
  * The second evaluation retains every unlocking push under
    all items pushed by the locking script.
  * The last push across the two scripts and the witness rule
    determine the selected verdict.
  * With one push on each side, the second payload decides truth.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {sigBytes pkBytes : List UInt8} {left right : List Token}

/-- The only token in a complete push sequence leaves no bytes. -/
theorem PushSequence.singleRead {bytes : List UInt8} {token : Token}
    (seq : PushSequence bytes [token]) :
    ∃ valid : 0 < bytes.length,
      Script.Token.read bytes[0] (bytes.drop 1) = some (token, []) ∧
      (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∧
      0 < token.data.length ∧ token.data.length ≤ 520 := by
  cases bytes with
  | nil => exact absurd (seq.nil_iff.mp rfl) (by simp)
  | cons op tail =>
    obtain ⟨head, rest, more, eq, read, pos, bound, suffix⟩ := seq.read
    cases eq
    rw [suffix.nil_iff.mpr rfl] at read
    exact ⟨by simp, read, pushBounds read pos, pos, bound⟩

/-- On a base stack with room for every new item, the payloads
in reverse order precede the original stack. -/
theorem eval_pushSequence_from (flags : Flags) (checker : SignatureChecker)
    (stack : List (List UInt8)) (seq : PushSequence pkBytes right)
    (size : pkBytes.length ≤ 10000) (room : stack.length + right.length ≤ 1000) :
    eval flags .base checker 0 pkBytes stack = .ok ((right.map Token.data).reverse ++ stack) := by
  simp only [eval, evalState]
  rw [ite_eq_right (by simp; omega), seq.run _ _ rfl (by simpa [ExecState.initial] using room)]
  simp [Except.map, ExecState.initial]

/-- Each script may push up to its individual byte limit. With
room on the combined stack, the final top must be true and a
witness must be absent when the witness rule is enabled. -/
theorem verifyScript_splitPushes (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (unlock : PushSequence sigBytes left) (lock : PushSequence pkBytes right)
    (sigSmall : sigBytes.length ≤ 10000) (pkSmall : pkBytes.length ≤ 10000)
    (depth : left.length + right.length ≤ 1000) :
    verifyScript flags ctx sigBytes pkBytes witness =
      if pushTruth (left ++ right) then
        if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok ()
      else .error .evalFalse := by
  obtain ⟨no, miss⟩ := lock.noTemplates
  have room : (left.map Token.data).reverse.length + right.length ≤ 1000 := by
    simpa using depth
  cases items : ((right.map Token.data).reverse ++ (left.map Token.data).reverse) <;>
    simp only [verifyScript, verifyLegacyStacks, eval_pushSequence flags _ unlock sigSmall
      (by omega), eval_pushSequence_from flags _ _ lock pkSmall room, no, miss, pushTruth,
      List.map_append, List.reverse_append, items]
  · rfl
  · rename_i top _
    cases castToBool top <;> cases flags.witness <;> cases flags.p2sh <;> rfl

variable {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}

/-- For two push sequences within the combined depth bound,
scriptCheck uses the final payload across the script boundary
and rejects an unexpected witness. -/
theorem scriptCheck_splitPushes (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = sigBytes) (pk : coin.output.scriptPubKey.code.val = pkBytes)
    (unlock : PushSequence sigBytes left) (lock : PushSequence pkBytes right)
    (sigSmall : sigBytes.length ≤ 10000) (pkSmall : pkBytes.length ≤ 10000)
    (depth : left.length + right.length ≤ 1000) :
    scriptCheck flags coins i tx =
      (pushTruth (left ++ right) && !(flags.witness && !(tx.inputWitness i).isEmpty)) := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_splitPushes flags _ _ unlock lock sigSmall pkSmall depth]
  cases pushTruth (left ++ right) <;> cases flags.witness <;>
    cases (tx.inputWitness i).isEmpty <;> rfl

/-- With one nonempty push on each side, the locking payload
decides truth even when the unlocking payload is false. -/
theorem scriptCheck_splitPush (flags : Flags) {first second : Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = sigBytes) (pk : coin.output.scriptPubKey.code.val = pkBytes)
    (unlock : PushSequence sigBytes [first]) (lock : PushSequence pkBytes [second])
    (sigSmall : sigBytes.length ≤ 10000) (pkSmall : pkBytes.length ≤ 10000) :
    scriptCheck flags coins i tx =
      (castToBool second.data && !(flags.witness && !(tx.inputWitness i).isEmpty)) :=
  scriptCheck_splitPushes flags ordered selected spent sig pk unlock lock sigSmall pkSmall (by simp)

end BtcLean.Impl.ISA.Spend
