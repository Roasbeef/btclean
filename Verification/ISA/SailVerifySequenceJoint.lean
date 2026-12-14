import SailVerifySequence
import SailExecuteSequence

/-!
  # The same selected spend on four machines and two Sail paths

  Each client runs on RV64 and x86-64. Sail also executes the client
  instructions on the two RV64 paths. The Go and C++ services remain
  their respective deterministic models. Each observation uses the
  same locking bytes, empty unlocking script and zero verification flags.

  Checked claims:
  * For a selected spend in a block within the weight limit, all four
    runs and both paired paths return the independent Script verdict.
  * Acceptance requires at most 1,000 pushes and a true last payload.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open Spend (PushSequence pushTruth)

variable {i : Nat} {bytes : List UInt8} {tokens : List Script.Token}
  {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}

/-- A single selection with the stated scripts supplies both clients'
machine inputs on both targets. The two additional RV64 paired paths
have the same Script result, including rejection at depth 1,001. -/
theorem agree_joint_of_weight {b : BtcLean.Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001) :
    let ok := Script.scriptCheck .none coins i tx
    ok = (decide (tokens.length ≤ 1000) && pushTruth tokens) ∧
      Spend.SequenceFixture.FourRuns i tx.body.inputs.val.length bytes tokens ok ∧
      SequenceFixture.PairedRun i tx.body.inputs.val.length bytes tokens ok ∧
      CoreSequence.PairedSpend bytes tokens ok := by
  obtain ⟨eq, four⟩ := Spend.SequenceFixture.agree_four
    (Spend.SequenceFixture.count_of_weight weight member) ordered selected spent sig pk
    seq small nonempty limit
  exact ⟨eq, four,
    SequenceFixture.agree_of_weight weight member ordered selected spent sig pk
      seq small nonempty limit,
    CoreSequence.agree_of_weight weight member ordered selected spent sig pk
      seq small nonempty limit⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.agree_joint_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck
