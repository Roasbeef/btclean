import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # The status that `ReceivedBlockTransactions` gives to the new block

  The node now has the data of the block. If segregated witness is active at its height, the
  data has the witnesses. A block that has not failed is now valid as far as its transactions
  tell.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The status of the block with the status `x`: with stored data, with stored witnesses if
`witness` is true, and at least valid up to its transactions unless it has failed. -/
def receivedStatus (witness : Bool) (x : Word) : Word :=
  let y := x ||| if witness then 136#64 else 8#64
  if y &&& 96#64 = 0#64 ∧ (y &&& 7#64).toNat ≤ 2 then y &&& 4294967288#64 ||| 3#64 else y

end BtcLean.Impl.ISA.RV64.Chain
