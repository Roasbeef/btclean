import BtcLean.Impl.ISA.Spend.ScriptPathVerdict
import BtcLean.Script.Spend.AnnexSpend
import BtcLean.Script.Spend.Properties

/-!
  # The Script rule for a Taproot script path that ends before its script runs

  Checked claims:
  * For the locking script OP_1 and a key of 32 bytes that is true as a stack
    element, an empty unlocking script, and a witness with a script and a
    control block, scriptCheck returns the early verdict if there is one.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script
open BtcLean.Script.Taproot (stripAnnex)

/-- scriptCheck returns the verdict that needs no run of the script. -/
theorem scriptCheck_taprootEarly {flags : Flags} {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {witness inputs : List (List UInt8)}
    {key control script : List UInt8} {ok : Bool}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: key)
    (held : tx.inputWitness i = witness)
    (split : (stripAnnex witness).reverse = control :: script :: inputs)
    (segwit : flags.witness = true) (taproot : flags.taproot = true)
    (size : key.length = 32) (yes : castToBool key = true)
    (early : earlyVerdict key control script = some ok) :
    scriptCheck flags coins i tx = ok := by
  have rule := earlyVerdict_rule (flags := flags) (ctx := ⟨coins.map Coin.output, i, tx⟩) split
    early
  rw [Bool.eq_iff_iff, ← rule, scriptCheck_eq flags ordered selected spent, left, right, held,
    verifyScript_eq_verifyTaproot segwit taproot _ size yes]
  cases verifyTaproot flags ⟨coins.map Coin.output, i, tx⟩ witness key <;> simp [spendVerdict]

end BtcLean.Impl.ISA.Spend
