import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # The stack frame of btcd's checkConnectBlock on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- What the function keeps on its stack. The arguments are the BlockChain, the node, the block
and the view, and there is no list for the spent coins. -/
structure JoinKept (u : Nat → Word) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551368#64) 8 = u 1
  /-- The BlockChain. -/
  chain : readLE m (u 2 + 8#64) 8 = u 10
  /-- The node. -/
  node : readLE m (u 2 + 16#64) 8 = u 11
  /-- The block. -/
  block : readLE m (u 2 + 24#64) 8 = u 12
  /-- The view. -/
  view : readLE m (u 2 + 32#64) 8 = u 13
  /-- There is no list. -/
  list : readLE m (u 2 + 40#64) 8 = 0#64
  /-- The place for the hash of the last block in the view. -/
  best : readLE m (u 2 + 18446744073709551512#64) 8 = u 13 + 8#64
  /-- The hash of the node. -/
  hash : readLE m (u 2 + 18446744073709551544#64) 8 = u 11 + 16#64
  /-- The map of the view. -/
  map : readLE m (u 13) 8 = p

end BtcLean.Impl.ISA.RV64.Chain
