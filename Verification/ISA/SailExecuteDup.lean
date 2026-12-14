import SailExecuteDupPath
import BtcLean.Impl.ISA.Spend.SequenceBound
import BtcLean.Impl.ISA.Spend.Payload

/-!
  # Selected-input Script verdict and the Sail OP_DUP return

  The selected unlocking script encodes one nonempty payload.
  Check its length from the actual token read. The spent script
  consists of OP_DUP and both machine and Script flags are zero.

  Checked claims:
  * The paired constructor and Execute returns give the same verdict
    as the independent scriptCheck, including negative zero.
  * Membership in a block within its weight limit supplies the
    selected input array bound.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.DupFixture

open Spend (PushSequence payloadLength scriptCheck_dup)

set_option maxRecDepth 65536

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {op : UInt8} {tail : List UInt8} {token : Script.Token}

/-- The checked OP_DUP run and scriptCheck give the truth of the
selected scriptSig payload with the original zero flags. -/
theorem agree (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (pk : coin.output.scriptPubKey.code.val = [118])
    (unlock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    Script.scriptCheck .none coins i tx = Script.castToBool token.data ∧
      PairedRun i tx.body.inputs.val.length (op :: tail)
        (Script.scriptCheck .none coins i tx) := by
  have seq := PushSequence.cons unlock pos bound .nil
  have small := payloadLength unlock bound
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have verdict : Script.scriptCheck .none coins i tx = Script.castToBool token.data := by
    rw [scriptCheck_dup .none ordered selected spent sig pk seq small (by simp)]
    simp [Script.Flags.none, Spend.pushTruth]
  exact ⟨verdict, verdict.symm ▸ run valid fit seq small⟩

/-- A weight-bounded block supplies the caller's input-count bound,
so the checked OP_DUP trace applies to every such selected input. -/
theorem agree_of_weight {b : BtcLean.Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (pk : coin.output.scriptPubKey.code.val = [118])
    (unlock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    PairedRun i tx.body.inputs.val.length (op :: tail) (Script.scriptCheck .none coins i tx) :=
  (agree (Spend.SequenceFixture.count_of_weight weight member) ordered selected spent sig pk
    unlock pos bound).2

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.DupFixture.agree
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.DupFixture.agree_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.DupFixture
