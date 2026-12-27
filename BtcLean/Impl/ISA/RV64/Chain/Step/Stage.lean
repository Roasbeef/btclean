/-!
  # The stage of Core's chain activation
-/

namespace BtcLean.Impl.ISA.RV64.Chain

/-- What the chain activation has added to the state of the node for a while. -/
structure Stage where
  /-- The number of its references to the block that the caller gave. -/
  refs : Nat
  /-- It has a pool for the transactions of disconnected blocks. -/
  pool : Bool
  /-- The number of blocks that it has connected. A list keeps them for other parts of the
  program. -/
  news : Nat

end BtcLean.Impl.ISA.RV64.Chain
