import Mathlib.Data.List.Basic

/-!
  # The sizes of a witness in the concrete memory

  Checked claims:
  * The definition bounds the number of items, their total size and the size
    of each one.
-/

namespace BtcLean.Impl.ISA.Core.WitnessLoader

/-- The witness has at most 2048 items, one MiB and 32736 bytes in one
item. -/
structure WitnessLimits (items : List (List UInt8)) : Prop where
  /-- The number of items. -/
  count : items.length ≤ 2048
  /-- The size of all items. -/
  total : items.flatten.length ≤ 2 ^ 20
  /-- The size of one item. -/
  each : ∀ item ∈ items, item.length ≤ 32736

end BtcLean.Impl.ISA.Core.WitnessLoader
