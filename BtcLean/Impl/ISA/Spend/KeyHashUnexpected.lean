import BtcLean.Impl.ISA.Spend.UnexpectedWitnessAgreement
import BtcLean.Impl.ISA.Spend.LegacyHashUnexpected

/-!
  # P2PKH with an unexpected witness on either btcd target

  The witness check during construction can precede both
  key comparison and DER validation. A single empty witness item
  is enough to take this branch.

  Checked claims:
  * Every complete bounded unlocking script reaches both rejections.
  * The strict and long ALL examples include the same witness item.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory Word)
open Tokenizer (word)
open RV64.EngineWitness (Segment old live)
open BtcLean.Script.Interpreter

variable {tx : Tx} {i : Nat} {coins : List Coin} {input : TxIn} {coin : Coin}
  {b : BtcLean.Block} {flags : Flags} {pk sig hash : List UInt8} {count n : Nat}
  {mr mx : Memory} {rv : Btcd.RiscV.State} {x : X86.State}

set_option maxRecDepth 65536

/-- With a witness on the selected P2PKH input, both constructors
return the Script rejection for any complete unlocking script up
to the byte limit, regardless of its stack effect. -/
theorem UnexpectedWitness.agree_keyHash_of_weight
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (first : Parses input.scriptSig.code.val) (small : input.scriptSig.code.val.length ≤ 10000)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (on : flags.witness = true) (p2sh : flags.p2sh = true)
    (unexpected : tx.inputWitness i ≠ []) :
    UnexpectedWitness.Agreement flags coins i tx input coin := by
  refine UnexpectedWitness.agree_of_weight weight member ordered selected spent first ?_
    small ?_ ?_ ?_ ?_ on p2sh unexpected
  · rw [pk]
    exact keyHashParses size
  · rw [pk, keyHashLength size]
    decide
  · apply List.ne_nil_of_length_pos
    rw [pk, keyHashLength size]
    decide
  · rw [pk]
    exact isPayToScriptHash_keyHashScript size
  · rw [pk]
    exact witnessProgram?_keyHashScript _

namespace LegacyHashExample

private def witnessBlock (f : Fixture) : Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[unexpected f], by change 1 < 2 ^ 64; decide⟩⟩

private theorem flagged (f : Fixture) (weight : (witnessBlock f).WeightWithinLimit)
    (spent : allCoins[2]? = some f.coin) (on : flags.witness = true)
    (p2sh : flags.p2sh = true) :
    UnexpectedWitness.Agreement flags allCoins 2 (unexpected f) f.input f.coin := by
  exact UnexpectedWitness.agree_keyHash_of_weight weight (.head _) rfl rfl spent
    f.seq.parses (f.seq.pairLength.trans (by decide)) f.pk f.size on p2sh
    (by intro empty; cases empty)

/-- On each of the two signed ALL inputs, the one empty witness
item alone is enough to return error 63 from both constructors.
The same result holds when strict DER is also required. -/
theorem unexpected_go_returns (on : flags.witness = true) (p2sh : flags.p2sh = true) :
    UnexpectedWitness.Agreement flags allCoins 2 (unexpected signedAll)
      signedAll.input signedAll.coin ∧
    UnexpectedWitness.Agreement flags allCoins 2 (unexpected laxAll)
      laxAll.input laxAll.coin :=
  ⟨flagged signedAll (by decide +kernel) signedAll_fields.2.2.1 on p2sh,
   flagged laxAll (by decide +kernel) lax_examples.1.2.2.1 on p2sh⟩

end LegacyHashExample

end BtcLean.Impl.ISA.Spend
