import BtcLean.Impl.ISA.Spend.Nops

/-!
  # A positive input stack and an empty locking script

  Checked claims:
  * OP_1 through OP_16 following a legal unlocking prefix leave
    a true item for the empty locking script. With witness checking
    off the selected spend succeeds.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- Without witness enforcement an empty output script accepts
the positive number left by the input script after 0 to 201 OP_NOPs. -/
theorem scriptCheck_numericEmpty (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {op : UInt8} {count n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = List.replicate count 97 ++ [op])
    (pk : coin.output.scriptPubKey.code.val = []) (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (off : flags.witness = false) : scriptCheck flags coins i tx = true := by
  have truth : castToBool (ScriptNum.encode n) = true := by
    interval_cases n <;> decide +kernel
  rw [scriptCheck_eq flags ordered selected spent, sig, pk]
  simp only [verifyScript, verifyLegacyStacks, eval_positiveNops flags _ limit pos bound opcode,
    eval_nil, truth, ↓reduceIte, off]
  cases flags.p2sh <;> rfl

end BtcLean.Impl.ISA.Spend
