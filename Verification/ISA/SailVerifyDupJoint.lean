import SailExecuteDup
import SailVerifyDup
import BtcLean.Impl.ISA.Spend.DupFour
import SailVerifySplitInitial

/-!
  # Both RV64 Sail paths for a selected OP_DUP spend

  A single selected input supplies the two separate interpreter
  calls in Core and the script switch inside btcd. Both machines
  retain the actual unlocking payload and test its duplicate.

  Checked claims:
  * Each of the four linked binaries returns the independent verdict.
  * The two RV64 traces also have paired Sail runs with that verdict.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open VerifySequenceFixture (regs live)
open VerifyWitness (sp low)

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {first : UInt8} {rest : List UInt8} {left : Script.Token}

/-- In a block within the weight limit, one nonempty unlocking push
and OP_DUP with flags clear give four linked verdicts and both
paired RV64 executions with the truth of the duplicated bytes. -/
theorem agree_dup_of_weight {b : BtcLean.Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = [118])
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520) :
    let ok := Script.scriptCheck .none coins i tx
    ok = Script.castToBool left.data ∧
      Spend.DupFixture.FourRuns i tx.body.inputs.val.length (first :: rest)
        left.data ok ∧
      DupFixture.PairedRun i tx.body.inputs.val.length (first :: rest) ok ∧
      CoreDup.PairedSpend live live sp low regs
        (VerifySplitFixture.memory (first :: rest) [118]) left.data ok := by
  obtain ⟨truth, four⟩ := Spend.DupFixture.agree_four_of_weight weight member
    ordered selected spent sig pk unlock nonempty limit
  exact ⟨truth, four, DupFixture.agree_of_weight weight member ordered selected spent
      sig pk unlock nonempty limit,
    CoreDup.liftRun (CoreSplit.initial (by decide)) four.2.1⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.agree_dup_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck
