import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The local variables of btcd's connectBestChain

  The function saves its arguments in the spill area of its caller. Its frame has the
  address of the hash of the previous block and the flag for a block below a checkpoint.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Go

/-- The address of the local variable that says whether the block was known to be
valid. -/
abbrev bestFlag (u : Nat → Word) : Word := u 2 + 18446744073709551456#64

/-- The function has started with the registers `u`, and the flag is not set. -/
structure BestSlots (S : Given) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The return address. -/
  back : readLE heap (u 2 + 18446744073709551328#64) 8 = u 1
  /-- The BlockChain. -/
  chain : readLE heap (u 2 + 8#64) 8 = u 10
  /-- The node of the block. -/
  node : readLE heap (u 2 + 16#64) 8 = u 11
  /-- The block. -/
  block : readLE heap (u 2 + 24#64) 8 = u 12
  /-- The address of the hash of the previous block. -/
  previous : readLE heap (u 2 + 18446744073709551520#64) 8 = S.data (u 12) + 4#64
  /-- The flag. -/
  slow : readLE heap (u 2 + 18446744073709551388#64) 4 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
