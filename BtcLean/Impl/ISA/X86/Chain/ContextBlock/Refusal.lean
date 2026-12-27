import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Fault
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Regs

/-!
  # The places of the rejections in ContextualCheckBlock of Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain.ContextBlock (Fault)

/-- The start of the code for a rejection. -/
inductive Refusal : Fault → Word → Prop where
  /-- A transaction is not final. -/
  | nonfinal : Refusal .nonfinal 287#64
  /-- The first script has another byte than the script for the height. -/
  | differs : Refusal .height 1768#64
  /-- The first script is too short. -/
  | short : Refusal .height 1928#64

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
