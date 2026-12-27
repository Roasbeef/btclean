import BtcLean.Impl.ISA.RV64.Chain.Go.Globals
import BtcLean.Impl.ISA.RV64.Chain.Go.Slice

/-!
  # The variables of verifyReorganizationValidity behind a failed check
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Go

/-- The error lies on the stack while the function marks the nodes. -/
structure FailSlots (sp b back y : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m sp 8 = back
  /-- The BlockChain. -/
  chain : readLE m (sp + 416#64) 8 = b
  /-- The table of the error. -/
  table : readLE m (sp + 104#64) 8 = ruleErrorTable
  /-- The error. -/
  error : readLE m (sp + 176#64) 8 = y

end BtcLean.Impl.ISA.RV64.Chain
