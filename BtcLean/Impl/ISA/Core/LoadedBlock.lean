import BtcLean.Impl.ISA.Core.LoadedInput
import BtcLean.Impl.ISA.Core.SpentLimits
import BtcLean.Impl.ISA.Spend.WitnessWeight

/-!
  # Every spend in a block fits in the concrete memory

  The conditions on the sizes of a loaded input follow from the weight limit of
  the block. What remains is a limit for single scripts and for the amount. The
  consensus rules also reject a longer script and a larger amount.

  Checked claims:
  * `longest_le_size`: no item is longer than the serialized witness.
  * `LoadedInput.of_weight`: each input of each transaction in a block within the
    weight limit is a loaded input.
  * `SpentLimits.of_weight`: so are its spent outputs.
-/

namespace BtcLean.Impl.ISA.Core

variable {b : Block} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin}

/-- No item of a witness is longer than the serialized witness. -/
theorem longest_le_size (items : List (List UInt8)) :
    longest items ≤ Script.witnessSerializedSize items := by
  refine longest_le fun item mem => ?_
  have part := List.single_le_sum (l := items.map fun item =>
    (CompactSize.encode (UInt64.ofNat item.length)).length + item.length) (by simp) _
    (List.mem_map_of_mem mem)
  exact (Nat.le_add_left _ _).trans (part.trans (Nat.le_add_left _ _))

/-- An input of a transaction in a block has all sizes for which the memory has
room, except that the locking script and the amount have their own limits. -/
theorem WitnessLoader.LoadedInput.of_weight (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000) :
    LoadedInput coins i tx input coin where
  limits := .of_weight weight member
  ordered := ordered
  selected := selected
  spent := spent
  amount := amount
  small := small
  witness := .of_fits (.of_weight weight member)
  joint := (Nat.add_le_add_left (longest_le_size _) _).trans
    (Spend.joint_of_weight weight member selected)

/-- The outputs that such a transaction spends have room if each of their
scripts has at most 10,000 bytes. -/
theorem TaprootLoader.SpentLimits.of_weight (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (each : ∀ c ∈ coins, c.output.scriptPubKey.code.val.length ≤ 10000) :
    SpentLimits (coins.map Coin.output) where
  count := by
    rw [List.length_map, ordered]
    exact (Spend.TxLimits.of_weight weight member).inputs
  each out mem := by
    obtain ⟨c, own, rfl⟩ := List.mem_map.mp mem
    exact each c own

end BtcLean.Impl.ISA.Core
