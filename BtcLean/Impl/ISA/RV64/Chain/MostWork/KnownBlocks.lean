import BtcLean.Impl.ISA.RV64.Chain.MostWork.BlockTree

/-!
  # The entries that the choice of the best chain can meet
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The entries `U` contain all their ancestors. The node has received all their blocks. -/
structure KnownBlocks (E : BlockTree) (U : List Word) : Prop where
  /-- No entry is at address zero. -/
  nonzero : ∀ e ∈ U, e ≠ 0#64
  /-- The entry of the previous block is one of them. -/
  closed : ∀ e ∈ U, E.prev e = 0#64 ∨ E.prev e ∈ U
  /-- It has a lower height. -/
  lower : ∀ e ∈ U, E.prev e ∈ U → (E.height (E.prev e)).toNat < (E.height e).toNat
  /-- The number of transactions is known, apart from the first block. -/
  counted : ∀ e ∈ U, E.txs e ≠ 0#64 ∨ E.height e = 0#64

end BtcLean.Impl.ISA.RV64.Chain
