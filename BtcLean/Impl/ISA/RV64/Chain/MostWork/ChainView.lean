import BtcLean.Impl.ISA.RV64.Chain.Shape

/-!
  # The state of Core's chain selection
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- What the chain selection reads and changes. -/
structure ChainView where
  /-- The address of the array with the active chain. -/
  array : Word
  /-- The entries of the active chain, from the first block to the tip. -/
  active : List Word
  /-- The nodes of the set of candidate tips. -/
  tips : Shape
  /-- The entry in each of these nodes. -/
  key : Word → Word
  /-- The nodes of the set of changed entries. -/
  changed : Shape
  /-- The entry in each of these nodes. -/
  changedKey : Word → Word
  /-- The status of each entry. -/
  status : Word → Word
  /-- The failed entry with the most work, or zero. -/
  worst : Word

end BtcLean.Impl.ISA.RV64.Chain
