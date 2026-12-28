import BtcLean.Impl.ISA.RV64.Chain.HoldSite
import BtcLean.Impl.ISA.RV64.Chain.Orphan
import BtcLean.Impl.ISA.RV64.Chain.OrphanLibrary

/-!
  # The call of btcd's processOrphans

  Checked claims: none. This module has the values at the call.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open Wide Go

/-- What the loop of processOrphans knows about its call. The bounds `most` and `step` are those
of one block. -/
structure OrphanEntry where
  /-- The inputs at the call. -/
  inputs : Given
  /-- The place where the function runs at the call. -/
  site : HoldSite
  /-- The coins at the call. -/
  coins : CoinState
  /-- The orphan pool at the call. -/
  pool : Orphans
  /-- The blocks of the pool. -/
  waiting : List Orphan
  /-- The hash of the new block. -/
  hash : Hash256
  /-- A bound on the number of coins in the cache. -/
  count : Nat
  /-- A bound on the number of nodes. -/
  nodes : Nat
  /-- A bound on the cost of one block. -/
  most : Nat
  /-- A bound on the number of coins that one block adds. -/
  step : Nat
  /-- The flags. -/
  flags : Word
  /-- The return address. -/
  ret : Word
  /-- The stack below the function. -/
  depth : Nat

/-- The cost of one waiting block. -/
def OrphanEntry.unit (E : OrphanEntry) (G : Program) (O : OrphanView) : Nat :=
  O.cost + E.most + G.fee + 32 * (2 * E.waiting.length + 2)

end BtcLean.Impl.ISA.RV64.Chain
