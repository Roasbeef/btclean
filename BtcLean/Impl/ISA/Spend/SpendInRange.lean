import BtcLean.Impl.ISA.Core.LoadedInput
import BtcLean.Impl.ISA.Core.SpentLimits
import BtcLean.Impl.ISA.Spend.ScriptPathItems

/-!
  # The spends that fit in all four example memories

  btcd and Bitcoin Core have one example memory each on RV64 and on x86-64. Every memory has
  room for spends up to a fixed size. This file states bounds that suffice for all four.

  Checked claims:
  * The bounds imply the ones of Core's memories.
  * A tapscript is an item of the witness, so it has at most 10,000 bytes.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Script.Taproot (stripAnnex)
open BtcLean.Serialize

/-- Input `i` of the transaction `tx` spends the output of `coin`, and the transaction spends
`coins`. Both scripts are complete, which means that no push is cut off at the end. -/
structure SpendInRange (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin) :
    Prop where
  /-- The transaction is not larger than a block. -/
  limits : TxLimits tx.body
  /-- There is one coin for each input. -/
  ordered : coins.length = tx.body.inputs.val.length
  /-- The input. -/
  selected : tx.body.inputs.val[i]? = some input
  /-- Its coin. -/
  spent : coins[i]? = some coin
  /-- The amount is not negative as a signed word. -/
  amount : coin.output.value.toBitVec.toNat < 2 ^ 63
  /-- The unlocking script. -/
  unlocking : input.scriptSig.code.val.length ≤ 10000 ∧ Parses input.scriptSig.code.val
  /-- The locking script. -/
  locking : coin.output.scriptPubKey.code.val.length ≤ 10000 ∧
    Parses coin.output.scriptPubKey.code.val
  /-- All spent outputs. -/
  outputs : SpentLimits (coins.map Coin.output)
  /-- The number of witness items. -/
  few : (tx.inputWitness i).length ≤ 2000
  /-- The size of one item. -/
  each : ∀ item ∈ tx.inputWitness i, item.length ≤ 10000
  /-- The size of all items. -/
  total : (tx.inputWitness i).flatten.length ≤ 2 ^ 20

variable {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}

/-- The spend fits in both memories for Core. -/
theorem SpendInRange.loaded (h : SpendInRange coins i tx input coin) :
    LoadedInput coins i tx input coin where
  limits := h.limits
  ordered := h.ordered
  selected := h.selected
  spent := h.spent
  amount := h.amount
  small := h.locking.1
  short := h.unlocking.1
  witness := ⟨h.few.trans (by decide), h.total, fun x mem => (h.each x mem).trans (by decide)⟩

/-- A tapscript has at most 10,000 bytes. -/
theorem SpendInRange.tapscript (h : SpendInRange coins i tx input coin)
    {control script : List UInt8} {inputs : List (List UInt8)}
    (split : (stripAnnex (tx.inputWitness i)).reverse = control :: script :: inputs) :
    script.length ≤ 10000 :=
  h.each script (List.mem_of_getElem? (split_items split).2.2.2)

end BtcLean.Impl.ISA.Spend
