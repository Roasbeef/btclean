import BtcLean.Impl.ISA.Spend.Empty
import BtcLean.Script.Interpreter.Properties

/-!
  # Scripts of more than 10,000 bytes

  Checked claims:
  * If the input script or the output script has more than 10,000 bytes, the Script rule
    refuses the spend for every witness and every set of flags.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {flags : Flags} {sig pk : List UInt8}

/-- The run of the longer script fails before its first opcode. -/
theorem verifyScript_tooLong (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (long : 10000 < sig.length ∨ 10000 < pk.length) :
    ∃ e, verifyScript flags ctx sig pk witness = .error (.script e) := by
  cases left : eval flags .base (ctx.signatureChecker none none) 0 sig [] with
  | error e =>
    refine ⟨e, ?_⟩
    simp only [verifyScript, verifyLegacyStacks, left]
    rfl
  | ok stack =>
    rcases long with long | long
    · rw [eval_of_length_gt _ rfl long] at left
      cases left
    refine ⟨.scriptSize, ?_⟩
    have right := eval_of_length_gt (flags := flags) (sigVersion := .base)
      (checker := ctx.signatureChecker none none) (validationWeight := 0) stack rfl long
    simp only [verifyScript, verifyLegacyStacks, left, right]
    rfl

/-- The Script rule refuses a spend with a script of more than 10,000 bytes. -/
theorem scriptCheck_tooLong (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (long : 10000 < input.scriptSig.code.val.length ∨
      10000 < coin.output.scriptPubKey.code.val.length) :
    scriptCheck flags coins i tx = false := by
  obtain ⟨_, failed⟩ := verifyScript_tooLong flags ⟨coins.map Coin.output, i, tx⟩
    (tx.inputWitness i) long
  rw [scriptCheck_eq flags ordered selected spent, failed]
  rfl

end BtcLean.Impl.ISA.Spend
