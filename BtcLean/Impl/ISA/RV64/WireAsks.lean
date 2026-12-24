import BtcLean.Impl.ISA.RV64.WireSpot

/-!
  # The entry of a wire writer on RV64

  Every wire writer gets the two words of its io.Writer in the first two
  argument registers.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV (Word State)

/-- The control state and the writer at the entry `base`. -/
structure Asks (S : Spot) (base : Word) (s : State) : Prop where
  /-- Execution is at the entry. -/
  pc : s.pc = base
  /-- The return link is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The stack pointer. -/
  stack : s.regs 2 = S.sp
  /-- The goroutine. -/
  thread : s.regs 27 = S.g
  /-- The method table. -/
  table : s.regs 10 = S.tab
  /-- The digest. -/
  digest : s.regs 11 = S.d

end BtcLean.Impl.ISA.RV64.Wire
