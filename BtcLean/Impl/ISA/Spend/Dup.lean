import BtcLean.Impl.ISA.Spend.PushSequence
import BtcLean.Impl.ISA.Spend.Underflow

/-!
  # OP_DUP at the start of the locking script

  The second interpreter call inherits the first call's stack.
  Copying its top preserves truth but needs one more slot. An
  empty stack and a full one fail for different reasons.

  Checked claims:
  * OP_DUP copies the top item or fails the stack size check.
  * For a complete unlocking sequence within the script and stack
    limits, the one-byte locking script accepts exactly when the
    last payload is true, the copy fits and no witness is unexpected.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- With an item to copy, OP_DUP duplicates that item if the new
depth fits. Otherwise evaluation fails with the stack size error. -/
theorem eval_dup (flags : Flags) (checker : SignatureChecker)
    (top : List UInt8) (stack : List (List UInt8)) :
    eval flags .base checker 0 [0x76] (top :: stack) =
      if stack.length + 1 < 1000 then .ok (top :: top :: stack) else .error .stackSize := by
  have read : Token.read 0x76 [] = some (⟨0x76, []⟩, []) := rfl
  have dup : Opcode.ofByte 0x76 = .dup := rfl
  have large : 1000 < stack.length + 1 + 1 ↔ ¬ stack.length + 1 < 1000 := by omega
  by_cases room : stack.length + 1 < 1000 <;>
    simp [room, eval, evalState, run_cons_of_read _ read, step, dispatch,
    countOpcode, SigVersion.isPreTapscript, dup, Opcode.isDisabled, execute,
    applyShuffle, shuffle, ExecState.initial, bind, Except.bind, checkStackSize, large,
    run_nil, Except.map]

/-- After a bounded sequence of unlocking pushes, a single OP_DUP
accepts a true top with room for its copy and no unexpected witness.
An empty stack, a false top and a full stack all reject. -/
theorem scriptCheck_dup (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {bytes : List UInt8} {tokens : List Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = bytes) (pk : coin.output.scriptPubKey.code.val = [0x76])
    (seq : PushSequence bytes tokens) (size : bytes.length ≤ 10000) (count : tokens.length ≤ 1000) :
    scriptCheck flags coins i tx =
      (decide (tokens.length < 1000) && pushTruth tokens &&
        !(flags.witness && !(tx.inputWitness i).isEmpty)) := by
  have depth : (tokens.map Token.data).reverse.length = tokens.length := by simp
  rw [scriptCheck_eq flags ordered selected spent, sig, pk]
  simp only [verifyScript, verifyLegacyStacks, eval_pushSequence flags _ seq size count, pushTruth]
  cases items : (tokens.map Token.data).reverse with
  | nil =>
    simp only [eval_underflow _ _ (op := 0x76) (tail := []) (by decide) (by decide),
      Bool.and_false, Bool.false_and]
    rfl
  | cons top stack =>
    rw [items, List.length_cons] at depth
    simp only [eval_dup, depth]
    by_cases room : tokens.length < 1000
    · simp only [room, ite_true, decide_true, Bool.true_and]
      cases castToBool top <;> cases flags.witness <;> cases flags.p2sh <;>
        cases (tx.inputWitness i).isEmpty <;> rfl
    · simp only [room, ite_false, decide_false, Bool.false_and]
      rfl

end BtcLean.Impl.ISA.Spend
