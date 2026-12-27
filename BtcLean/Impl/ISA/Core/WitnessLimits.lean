import BtcLean.Impl.ISA.Core.StackUnits

/-!
  # The sizes of a witness in the concrete memory

  Checked claims:
  * The definition bounds the number of items, their total size and the size
    of each one.
  * `WitnessLimits.units`: a copy of the witness takes at most 2305 units of
    storage.
-/

namespace BtcLean.Impl.ISA.Core.WitnessLoader

/-- The witness has at most 2304 items, one MiB and 32736 bytes in one
item. -/
structure WitnessLimits (items : List (List UInt8)) : Prop where
  /-- The number of items. -/
  count : items.length ≤ 2304
  /-- The size of all items. -/
  total : items.flatten.length ≤ 2 ^ 20
  /-- The size of one item. -/
  each : ∀ item ∈ items, item.length ≤ 32736

/-- A copy of the witness takes at most 2305 units of storage. -/
theorem WitnessLimits.units {items : List (List UInt8)} (limits : WitnessLimits items) :
    witnessUnits items ≤ 2305 := by
  rw [witnessUnits_short (limits.count.trans (by decide)) fun x mem =>
    (limits.each x mem).trans (by decide)]
  exact Nat.succ_le_succ limits.count

end BtcLean.Impl.ISA.Core.WitnessLoader
