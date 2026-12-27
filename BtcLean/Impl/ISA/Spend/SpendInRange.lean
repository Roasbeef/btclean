import BtcLean.Impl.ISA.Core.LoadedBlock
import BtcLean.Impl.ISA.Spend.LongScript

/-!
  # The spends that fit in all four example memories

  btcd and Bitcoin Core have one example memory each on RV64 and on x86-64. Every memory has
  room for each spend that a block can hold. This file states the bounds that all four share.

  Checked claims:
  * The bounds imply the ones of Core's memories.
  * `SpendInRange.of_weight`: for an input of a transaction in a block, all sizes of the
    transaction, of its scripts and of the witness follow from the weight limit of the block.
  * `SpendInRange.of_valid`: if the Script check accepts every input of the transaction, then no
    condition on the spent scripts remains either.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Script (scriptCheck witnessSerializedSize)
open BtcLean.Serialize

/-- Input `i` of the transaction `tx` spends the output of `coin`, and the transaction spends
`coins`. A spent script can be any list of at most 10,000 bytes, and the script of an input can be
as long as the transaction. -/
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
  /-- The locking script. -/
  locking : coin.output.scriptPubKey.code.val.length ≤ 10000
  /-- All spent outputs. -/
  outputs : SpentLimits (coins.map Coin.output)
  /-- The script of the input and its witness are not larger than a block. -/
  joint : input.scriptSig.code.val.length + witnessSerializedSize (tx.inputWitness i) ≤ 4000000

variable {b : Block} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}
  {flags : Script.Flags}

/-- The witness is not larger than a block. -/
theorem SpendInRange.fits (h : SpendInRange coins i tx input coin) :
    WitnessFits (tx.inputWitness i) :=
  (Nat.le_add_left _ _).trans h.joint

/-- The spend fits in both memories for Core. -/
theorem SpendInRange.loaded (h : SpendInRange coins i tx input coin) :
    LoadedInput coins i tx input coin where
  limits := h.limits
  ordered := h.ordered
  selected := h.selected
  spent := h.spent
  amount := h.amount
  small := h.locking
  witness := .of_fits h.fits
  joint := (Nat.add_le_add_left (Core.longest_le_size _) _).trans h.joint

/-- Each input of a transaction in a block is in range if the spent scripts and the amount are. No
condition on the size of the transaction, of an input script, of the witness or of a tapscript
remains. -/
theorem SpendInRange.of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (each : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ 10000) :
    SpendInRange coins i tx input coin where
  limits := .of_weight weight member
  ordered := ordered
  selected := selected
  spent := spent
  amount := amount
  locking := each coin (List.mem_of_getElem? spent)
  outputs := .of_weight weight member ordered each
  joint := joint_of_weight weight member selected

/-- Each input of a transaction in a block is in range if the Script check accepts all inputs of
the transaction, because the check refuses longer scripts. -/
theorem SpendInRange.of_valid (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (valid : ∀ k < tx.body.inputs.val.length, scriptCheck flags coins k tx = true) :
    SpendInRange coins i tx input coin := by
  have small {k : Nat} {source : TxIn} {c : Coin} (one : tx.body.inputs.val[k]? = some source)
      (two : coins[k]? = some c) : c.output.scriptPubKey.code.val.length ≤ 10000 := by
    by_contra long
    have := valid k (List.getElem?_eq_some_iff.mp one).choose
    rw [scriptCheck_long flags ordered one two (.inr (by omega))] at this
    cases this
  refine .of_weight weight member ordered selected spent amount fun c own => ?_
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem own
  exact small (List.getElem?_eq_getElem (ordered ▸ lt)) (List.getElem?_eq_getElem lt)

end BtcLean.Impl.ISA.Spend
