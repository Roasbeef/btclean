import BtcLean.Impl.ISA.Spend.Constants

/-!
  # A positive scriptSig followed by an empty locking script

  The empty script preserves the number left by the unlocking
  script. Neither template matches the spent output.

  Checked claims:
  * A single OP_1 through OP_16 accepts this spend unless witness
    checking finds a nonempty witness.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- A positive small integer followed by the empty program leaves
a true stack item. The selected input fails exactly when its
witness is unexpected. -/
theorem scriptCheck_savedEmpty (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {op : UInt8} {n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [op]) (pk : coin.output.scriptPubKey.code.val = [])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    scriptCheck flags coins i tx = (!flags.witness || (tx.inputWitness i).isEmpty) := by
  have truth : castToBool (ScriptNum.encode n) = true := by
    interval_cases n <;> decide +kernel
  rw [scriptCheck_eq flags ordered selected spent, sig, pk]
  simp only [verifyScript, verifyLegacyStacks, eval_positive flags _ pos bound opcode,
    eval_nil, truth, ↓reduceIte]
  cases flags.witness <;> cases flags.p2sh <;> cases (tx.inputWitness i).isEmpty <;> rfl

end BtcLean.Impl.ISA.Spend
