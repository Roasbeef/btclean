import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Fault
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Regs

/-!
  # The places of the rejections in ContextualCheckBlock of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The start of the code for a rejection. -/
inductive Refusal : Fault → Word → Prop where
  /-- A transaction is not final. -/
  | nonfinal : Refusal .nonfinal 230#64
  /-- The first script has another byte than the script for the height. -/
  | differs : Refusal .height 572#64
  /-- The first script is too short. -/
  | short : Refusal .height 1316#64

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
