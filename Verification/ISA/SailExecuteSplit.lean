import SailExecuteSplitPath
import BtcLean.Impl.ISA.Spend.SequenceBound
import BtcLean.Impl.ISA.Spend.Payload

/-!
  # A selected spend with one push in each script in RV64 Sail

  The transaction supplies the unlocking item at the selected input.
  The spent output supplies the locking item. Each read exhausts its
  own script and each payload has between one and 520 bytes. All
  verification flags are off.

  Checked claims:
  * Sail pairs the constructor and Execute returns. The final nil test
    gives the selected Script verdict.
  * Every instruction between the four allocation responses, two DropN
    copies and optional rejection copy is paired. Go runtime responses
    remain explicit external transitions.
  * Membership in a block within the weight limit suffices for the
    caller's input array.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture

open Spend (PushSequence payloadLength scriptCheck_splitPush)

set_option maxRecDepth 65536

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {first op : UInt8} {rest tail : List UInt8} {left token : Script.Token}

/-- For any selected input in the layout, the paired Execute
return has the truth of the locking item under the zero-flag rule. -/
theorem agree (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    Script.scriptCheck .none coins i tx = Script.castToBool token.data ∧
      PairedRun i tx.body.inputs.val.length (first :: rest) (op :: tail)
        (Script.scriptCheck .none coins i tx) := by
  have unlocks := PushSequence.cons unlock nonempty limit .nil
  have locks := PushSequence.cons lock pos bound .nil
  have a := payloadLength unlock limit
  have b := payloadLength lock bound
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have verdict : Script.scriptCheck .none coins i tx = Script.castToBool token.data := by
    rw [scriptCheck_splitPush .none ordered selected spent sig pk unlocks locks a b]
    simp [Script.Flags.none]
  exact ⟨verdict, verdict.symm ▸ run valid fit unlocks locks a b⟩

/-- A block within the weight limit has room for any selected input
of any member transaction in this caller's slot array. -/
theorem agree_of_weight {b : BtcLean.Block} (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    PairedRun i tx.body.inputs.val.length (first :: rest) (op :: tail)
      (Script.scriptCheck .none coins i tx) :=
  (agree (Spend.SequenceFixture.count_of_weight weight member) ordered selected spent sig pk
    unlock nonempty limit lock pos bound).2

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture.agree
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture.agree_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture
