import BtcLean.Impl.ISA.Core.StackUnits
import BtcLean.Impl.ISA.Spend.WitnessSize

/-!
  # The sizes of a witness in the concrete memory

  Checked claims:
  * The definition bounds the size of all items together with their number.
  * `WitnessLimits.of_fits`: every witness whose serialization fits in a block
    is within this bound.
  * `WitnessLimits.units`: a copy of the witness takes at most 4,600,000 units
    of storage.
-/

namespace BtcLean.Impl.ISA.Core.WitnessLoader

/-- The bytes of the items and one more byte for each item take at most
4,000,000 bytes, the largest weight of a block. -/
structure WitnessLimits (items : List (List UInt8)) : Prop where
  /-- The size of all items and their number. -/
  total : items.flatten.length + items.length ≤ 4000000

namespace WitnessLimits

variable {items : List (List UInt8)}

/-- A witness whose serialization is not larger than a block is within the
limits. -/
theorem of_fits (fits : Spend.WitnessFits items) : WitnessLimits items := by
  have same : (items.map fun item => item.length + 1).sum =
      items.flatten.length + items.length := by
    clear fits
    induction items with
    | nil => rfl
    | cons x rest hyp =>
      rw [List.map_cons, List.sum_cons, hyp, List.flatten_cons, List.length_append,
        List.length_cons]
      omega
  exact ⟨same ▸ fits.total⟩

/-- The number of items. -/
theorem count (limits : WitnessLimits items) : items.length ≤ 4000000 :=
  (Nat.le_add_left _ _).trans limits.total

/-- The size of one item. -/
theorem each (limits : WitnessLimits items) : ∀ item ∈ items, item.length ≤ 4000000 := by
  intro item mem
  have part := (List.sublist_flatten_of_mem mem).length_le
  have := limits.total
  omega

/-- A copy of the witness takes at most this many units of storage. -/
theorem units (limits : WitnessLimits items) : witnessUnits items ≤ 4600000 := by
  have parts : 65536 * (items.map fun x => ISA.units x.length).sum ≤
      items.flatten.length + 73727 * items.length := by
    clear limits
    induction items with
    | nil => exact le_rfl
    | cons x rest hyp =>
      rw [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, List.length_cons]
      unfold ISA.units at hyp ⊢
      omega
  have total := limits.total
  unfold witnessUnits
  have headers : ISA.units (24 * items.length) = (24 * items.length + 8191) / 65536 + 1 := rfl
  omega

end WitnessLimits

end BtcLean.Impl.ISA.Core.WitnessLoader
