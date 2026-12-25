import BtcLean.Impl.ISA.LoopVerdict
import BtcLean.Impl.ISA.RV64.LoopTurns

/-!
  # The return of btcd's loop on RV64

  After the last script the loop returns the verdict on the final stack to its
  caller.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop

/-- The loop returned to its caller. The result is nil if and only if the stack
meets the rule. -/
structure Left (j : Job) (w : Turn) (link : Word) (clean : Bool) (stack : List (List UInt8))
    (m : Memory) (t : State) : Prop where
  /-- The return address. -/
  pc : t.pc = link &&& ~~~1
  /-- The stack pointer. -/
  sp : t.regs 2 = w.a.sp + 24
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The verdict. -/
  verdict : t.regs 10 = 0 ↔ TopTrue clean stack
  /-- The changes. -/
  spent : ∃ cost, GoSpent j.H w.a.sp (turnWords j.pl) cost m t.mem

end BtcLean.Impl.ISA.RV64.Loop
