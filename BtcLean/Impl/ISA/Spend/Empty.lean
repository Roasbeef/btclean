import BtcLean.Script.Spend.ScriptCheck
import BtcLean.Script.Interpreter.Properties

/-!
  # Rejection before the first opcode

  The Go constructor can reject two empty scripts before building
  an engine. The ordinary Script rule reaches an empty final stack.
  Neither decision depends on witness data or signature checks.

  Checked claims:
  * Two empty scripts fail with evalFalse for any flags and witness.
  * Every represented spend with these scripts fails scriptCheck.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- With two empty scripts, neither execution puts a value on the stack. -/
theorem verifyScript_empty (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8)) :
    verifyScript flags ctx [] [] witness = .error .evalFalse := by
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil]
  rfl

/-- A transaction input whose scriptSig and spent scriptPubKey are both
empty fails scriptCheck for any witness and any consensus flags. -/
theorem scriptCheck_empty (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = []) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk, verifyScript_empty]
  rfl

end BtcLean.Impl.ISA.Spend
