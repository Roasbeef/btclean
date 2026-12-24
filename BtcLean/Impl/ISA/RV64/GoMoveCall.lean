import BtcLean.Impl.ISA.LegacyBuffer
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The entry of the Go byte move

  runtime.memmove takes a destination, a source and a length. A caller must
  show that the source can be read and the destination can be written.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

/-- The entry condition of the move: destination, source and length are in
registers 10, 11 and 12. -/
structure MoveCall (p : Permissions) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64MemmoveBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64MemmoveBase btcdRV64Memmove s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The whole source can be read. -/
  read : Span p.readable (s.regs 11) (s.regs 12).toNat
  /-- The whole destination can be written. -/
  write : Span p.writable (s.regs 10) (s.regs 12).toNat

end BtcLean.Impl.ISA.RV64
