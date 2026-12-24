import BtcLean.Impl.ISA.RV64.GoMoveCall

/-!
  # The return of the Go byte move

  The destination holds the source bytes, and no other byte changed.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

/-- The return of the move. Only the stack pointer and the goroutine
register are known to survive. -/
structure MoveReply (s t : State) : Prop where
  /-- Execution resumes at the link. -/
  pc : t.pc = s.regs 1
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The destination holds the old source bytes. -/
  mem : t.mem = LegacyBuffer.move s.mem (s.regs 10) (s.regs 11) (s.regs 12)

end BtcLean.Impl.ISA.RV64
