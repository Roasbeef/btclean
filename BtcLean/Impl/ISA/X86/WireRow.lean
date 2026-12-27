import BtcLean.Impl.ISA.WirePort
import BtcLean.Impl.ISA.X86.GoRuns

/-!
  # The arguments of btcd's record writers on x86-64

  The writers of an outpoint, an input and an output take the same registers.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Wire (Port)

/-- The writer, the record at `row` and the buffer. -/
structure Row (w : Port) (b row : Word) (s : State) : Prop where
  /-- The method table. -/
  tab : s.regs 0 = w.tab
  /-- The object behind the writer. -/
  sink : s.regs 3 = w.sink
  /-- The record. -/
  ptr : s.regs 6 = row
  /-- The buffer. -/
  buffer : s.regs 8 = b
  /-- Its length. -/
  len : s.regs 9 = 8
  /-- Its capacity. -/
  cap : s.regs 10 = 8

end BtcLean.Impl.ISA.X86.Wire
