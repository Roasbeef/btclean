import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The arguments of verifyReorganizationValidity on the stack
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The function keeps its arguments and the tip `t` of the best chain in its frame. -/
structure StartSlots (sp back b D L t : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m sp 8 = back
  /-- The BlockChain. -/
  chain : readLE m (sp + 416#64) 8 = b
  /-- The list of the blocks to detach. -/
  down : readLE m (sp + 424#64) 8 = D
  /-- The list of the blocks to attach. -/
  up : readLE m (sp + 432#64) 8 = L
  /-- The tip. -/
  tip : readLE m (sp + 168#64) 8 = t

end BtcLean.Impl.ISA.RV64.Chain
