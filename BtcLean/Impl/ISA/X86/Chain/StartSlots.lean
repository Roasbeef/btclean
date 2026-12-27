import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The arguments of verifyReorganizationValidity on the stack on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The function keeps its arguments and the tip `t` of the best chain in its frame. -/
structure StartSlots (sp back base b D L t : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (sp + 408#64) 8 = back
  /-- The saved RBP. -/
  base : readLE m (sp + 400#64) 8 = base
  /-- The BlockChain. -/
  chain : readLE m (sp + 432#64) 8 = b
  /-- The list of the blocks to detach. -/
  down : readLE m (sp + 440#64) 8 = D
  /-- The list of the blocks to attach. -/
  up : readLE m (sp + 448#64) 8 = L
  /-- The tip. -/
  tip : readLE m (sp + 160#64) 8 = t

end BtcLean.Impl.ISA.X86.Chain
