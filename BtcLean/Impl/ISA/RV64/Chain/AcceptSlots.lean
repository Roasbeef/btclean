import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The local variables of btcd's maybeAcceptBlockHeader

  The function saves its arguments in the spill area of its caller. Its frame
  has the addresses of the parent and of the node of the new block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The function has started with the registers `u`. The parent has the node `p`.
The new block has the node `a`. -/
structure AcceptSlots (u : Nat → Word) (p a : Word) (heap : Memory) : Prop where
  /-- The return address. -/
  back : readLE heap (u 2 + 18446744073709551368#64) 8 = u 1
  /-- The BlockChain. -/
  chain : readLE heap (u 2 + 8#64) 8 = u 10
  /-- The header. -/
  header : readLE heap (u 2 + 16#64) 8 = u 11
  /-- The flags. -/
  flags : readLE heap (u 2 + 24#64) 4 = u 12 &&& 0xffffffff#64
  /-- Whether to skip the checkpoints. -/
  skip : readLE heap (u 2 + 28#64) 1 = u 13 &&& 0xff#64
  /-- The address of the hash of the previous block. -/
  previous : readLE heap (u 2 + 18446744073709551512#64) 8 = u 11 + 4#64
  /-- The parent. -/
  parent : readLE heap (u 2 + 18446744073709551504#64) 8 = p
  /-- The node of the new block. -/
  node : readLE heap (u 2 + 18446744073709551520#64) 8 = a

end BtcLean.Impl.ISA.RV64.Chain
