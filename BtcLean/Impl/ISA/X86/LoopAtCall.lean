import BtcLean.Impl.ISA.LoopPrimed
import BtcLean.Impl.ISA.X86.LoopInline

/-!
  # The call of Step in btcd's x86-64 script loop

  The loop calls Step for every opcode. The stack may have more items than the
  limit of the rule, because btcd compares its size with the limit only after an
  opcode. This happens at the first opcode of a witness script.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages

/-- The state at the entry of Step, with any number of items on the stack. -/
structure AtCall (j : Job) (w : Turn) (s : State) : Prop where
  /-- Execution is at the entry, with the stack pointer and the goroutine. -/
  run : Runs btcdAMD64EngineStepBase w.a.sp w.g s
  /-- The return address is canonical. -/
  canonical : (readLE s.mem w.a.sp 8).toNat < 2 ^ 47
  /-- The permitted addresses are user addresses. -/
  user : Canonical j.p
  /-- The argument is the engine. -/
  self : s.regs 0 = j.pl.vm
  /-- The memory is ready for the next opcode, if the table has room for it. -/
  primed : Primed (j.under 256) w s.mem

end BtcLean.Impl.ISA.X86.Loop
