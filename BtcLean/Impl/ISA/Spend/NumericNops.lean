import BtcLean.Impl.ISA.Spend.Nops

/-!
  # A positive input stack followed by OP_NOPs

  Checked claims:
  * OP_1 through OP_16 following a legal unlocking prefix leave
    a true item. A separate legal count of OP_NOPs in the locking
    script preserves the item and the selected spend succeeds with
    both template checks off.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- With both template rules disabled, a positive final number in
the input script remains true after either script's OP_NOPs. -/
theorem scriptCheck_numericNops (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {op : UInt8} {count n length : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = List.replicate count 97 ++ [op])
    (pk : coin.output.scriptPubKey.code.val = List.replicate length 97)
    (limit : count ≤ 201) (legal : length ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (legacy : flags.p2sh = false) (off : flags.witness = false) :
    scriptCheck flags coins i tx = true := by
  have truth : castToBool (ScriptNum.encode n) = true := by
    interval_cases n <;> decide +kernel
  rw [scriptCheck_eq flags ordered selected spent, sig, pk]
  simp only [verifyScript, verifyLegacyStacks, eval_positiveNops flags _ limit pos bound opcode,
    eval_nops flags _ (stack := [ScriptNum.encode n]) (by simp) legal, truth, ↓reduceIte,
    legacy, off]
  rfl

end BtcLean.Impl.ISA.Spend
