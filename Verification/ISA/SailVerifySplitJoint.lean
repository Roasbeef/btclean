import SailExecuteSplit
import SailVerifySplit
import SailVerifySplitInitial

/-!
  # Both RV64 Sail paths for a selected two-script spend

  A single selected input supplies the two separate interpreter
  calls in Core and the script switch inside btcd. Both machines
  retain the actual unlocking payload and test the locking payload.

  Checked claims:
  * Each of the four linked binaries returns the independent verdict.
  * The two RV64 traces also have paired Sail runs with that verdict.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open VerifySequenceFixture (regs live)
open VerifyWitness (sp low)

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {first op : UInt8} {rest tail : List UInt8} {left token : Script.Token}

/-- In a block within the weight limit, one legal nonempty push per
script and zero flags give the four linked returns and both paired
RV64 executions with the truth of the locking item. -/
theorem agree_split_of_weight {b : BtcLean.Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    let ok := Script.scriptCheck .none coins i tx
    ok = Script.castToBool token.data ∧
      Spend.SplitFixture.FourRuns i tx.body.inputs.val.length (first :: rest) (op :: tail)
        left.data token.data ok ∧
      SplitFixture.PairedRun i tx.body.inputs.val.length (first :: rest) (op :: tail) ok ∧
      CoreSplit.PairedSpend live live sp low regs
        (VerifySplitFixture.memory (first :: rest) (op :: tail)) left.data token.data ok := by
  obtain ⟨truth, four⟩ := Spend.SplitFixture.agree_four_of_weight weight member
    ordered selected spent sig pk unlock nonempty limit lock pos bound
  exact ⟨truth, four, SplitFixture.agree_of_weight weight member ordered selected spent
      sig pk unlock nonempty limit lock pos bound,
    CoreSplit.liftRun (CoreSplit.initial (Spend.payloadLength lock bound)) four.2.1⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.agree_split_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck
