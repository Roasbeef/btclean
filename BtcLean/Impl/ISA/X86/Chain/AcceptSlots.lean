import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The local variables of maybeAcceptBlockHeader on x86-64

  The function keeps its arguments and some addresses on the stack. Later parts
  read them.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The function has started with the registers `u`. The parent has the node `p`.
The new block has the node `a`. -/
structure AcceptSlots (u : Nat → Word) (p a : Word) (heap : Memory) : Prop where
  /-- The BlockChain. -/
  chain : readLE heap (u 4 + 8#64) 8 = u 0
  /-- The header. -/
  header : readLE heap (u 4 + 16#64) 8 = u 3
  /-- The flags. -/
  flags : readLE heap (u 4 + 24#64) 4 = u 1 &&& 0xffffffff#64
  /-- Whether to skip the checkpoints. -/
  skip : readLE heap (u 4 + 28#64) 1 = u 7 &&& 0xff#64
  /-- The address of the hash of the previous block. -/
  previous : readLE heap (u 4 + 18446744073709551504#64) 8 = u 3 + 4#64
  /-- The parent. -/
  parent : readLE heap (u 4 + 18446744073709551496#64) 8 = p
  /-- The node of the new block. -/
  node : readLE heap (u 4 + 18446744073709551512#64) 8 = a

end BtcLean.Impl.ISA.X86.Chain
