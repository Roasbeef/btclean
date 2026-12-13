import BtcLean.Impl.ISA.Spend.Nops

/-!
  # Count error at the selected transaction input

  With an empty unlocking script, the locking interpreter starts
  from the empty stack. A count failure precedes the top-item,
  P2SH and witness tests.

  Checked claims:
  * Any counted opcode after 201 leading OP_NOPs rejects the
    selected input regardless of its witness or consensus flags.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- With an empty unlocking script, the 202nd counted operation in
this prefix causes the locking script to fail before the witness test. -/
theorem verifyScript_overCount (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (tail : List UInt8) {op : UInt8} (high : 96 < op.toNat)
    (size : 202 + tail.length ≤ 10000) :
    verifyScript flags ctx [] (List.replicate 201 97 ++ op :: tail) witness =
      .error (.script .opCount) := by
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil,
    eval_overCount flags _ tail high (by decide : ([] : List (List UInt8)).length ≤ 1000) size]
  rfl

/-- The selected input fails for all flags and witnesses when its
unlocking script is empty and its output begins with 201 OP_NOPs
and another counted opcode, within the script length limit. -/
theorem scriptCheck_overCount (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {op : UInt8} {tail : List UInt8}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = List.replicate 201 97 ++ op :: tail)
    (high : 96 < op.toNat) (size : 202 + tail.length ≤ 10000) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk, verifyScript_overCount flags _ _ tail
    high size]
  rfl

end BtcLean.Impl.ISA.Spend
