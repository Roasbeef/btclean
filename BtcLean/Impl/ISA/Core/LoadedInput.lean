import BtcLean.Impl.ISA.Core.StackUnits
import BtcLean.Impl.ISA.Core.WitnessLimits
import BtcLean.Impl.ISA.Spend.LegacyRules
import BtcLean.Impl.ISA.Spend.TxLimits

/-!
  # An input that fits in the concrete memory

  The loaded examples put a transaction, both scripts and the witness at
  fixed addresses. So their sizes are bounded. The bound of the transaction is
  also one for the unlocking script.

  Checked claims:
  * The number of the input fits in the field of the checker.
  * The amount of the coin is the amount of the spend.
  * The unlocking script has at most one MiB.
-/

namespace BtcLean.Impl.ISA.Core.WitnessLoader

open BtcLean.Impl.ISA.Spend (inputSpend)

/-- Input `i` of a transaction with sizes for which the caller's memory has
room. -/
structure LoadedInput (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin) :
    Prop where
  /-- The transaction is not larger than a block. -/
  limits : Spend.TxLimits tx.body
  /-- There is one coin for each input. -/
  ordered : coins.length = tx.body.inputs.val.length
  /-- The input. -/
  selected : tx.body.inputs.val[i]? = some input
  /-- Its coin. -/
  spent : coins[i]? = some coin
  /-- The amount is not negative as a signed word. -/
  amount : coin.output.value.toBitVec.toNat < 2 ^ 63
  /-- The size of the locking script. -/
  small : coin.output.scriptPubKey.code.val.length ≤ 10000
  /-- The size of the witness. -/
  witness : WitnessLimits (tx.inputWitness i)
  /-- The unlocking script and one item of the witness fit in a block together. -/
  joint : input.scriptSig.code.val.length + longest (tx.inputWitness i) ≤ 4000000

variable {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}

/-- The input exists. -/
theorem LoadedInput.valid (h : LoadedInput coins i tx input coin) :
    i < tx.body.inputs.val.length :=
  (List.getElem?_eq_some_iff.mp h.selected).choose

/-- Its number fits in the field of the checker. -/
theorem LoadedInput.index (h : LoadedInput coins i tx input coin) : i < 2 ^ 32 := by
  have := h.valid
  have := h.limits.inputs
  omega

/-- The unlocking script is a part of the transaction. -/
theorem LoadedInput.short (h : LoadedInput coins i tx input coin) :
    input.scriptSig.code.val.length ≤ 1048576 :=
  (List.le_sum_of_mem (List.mem_map.mpr ⟨input, List.mem_of_getElem? h.selected, rfl⟩)).trans
    h.limits.unlocking

/-- The amount of the coin is the amount of the spend. -/
theorem LoadedInput.paid (h : LoadedInput coins i tx input coin) :
    (inputSpend coins i tx).amount = coin.output.value := by
  simp [Script.SpendContext.amount, h.spent]

end BtcLean.Impl.ISA.Core.WitnessLoader
