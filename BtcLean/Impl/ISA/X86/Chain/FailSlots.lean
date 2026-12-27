import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.X86.Chain.Go.Globals
import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The variables of verifyReorganizationValidity behind a failed check on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Go

/-- The error lies on the stack while the function marks the nodes. -/
structure FailSlots (sp b back base y : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (sp + 408#64) 8 = back
  /-- The saved RBP. -/
  base : readLE m (sp + 400#64) 8 = base
  /-- The BlockChain. -/
  chain : readLE m (sp + 432#64) 8 = b
  /-- The table of the error. -/
  table : readLE m (sp + 96#64) 8 = ruleErrorTable
  /-- The error. -/
  error : readLE m (sp + 168#64) 8 = y

end BtcLean.Impl.ISA.X86.Chain
