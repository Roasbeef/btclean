import BtcLean.Script.Spend.ScriptCheck

/-!
  # An active P2SH check rejects a non-push unlocking script

  The reference interpreter may report an error during the base
  scripts before reaching the P2SH check. If it reaches that check,
  a non-push scriptSig fails before redeem-script execution.

  Checked claims:
  * A matching P2SH scriptPubKey with P2SH enabled and a non-push
    scriptSig cannot pass scriptCheck, for any witness or other flags.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- With P2SH active and a matching spent script, an unlocking script
that fails the push-only predicate makes the selected spend fail. -/
theorem scriptCheck_notPushOnly {flags : Flags} {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (active : flags.p2sh = true) (hash : isPayToScriptHash coin.output.scriptPubKey.code.val = true)
    (bad : isPushOnly input.scriptSig.code.val = false) :
    scriptCheck flags coins i tx = false := by
  have nonempty : input.scriptSig.code.val ≠ [] := by
    intro empty
    rw [empty, isPushOnly] at bad
    cases bad
  rw [scriptCheck_eq flags ordered selected spent]
  simp only [verifyScript, active, hash, Bool.and_self, ite_true, verifyPayToScriptHash, bad,
    Bool.not_false, bind, Except.bind]
  split
  · rfl
  cases flags.witness <;> cases witnessProgram? coin.output.scriptPubKey.code.val <;>
    simp [spendVerdict, nonempty]

end BtcLean.Impl.ISA.Spend
