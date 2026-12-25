import BtcLean.Impl.ISA.RV64.GoSlice
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.StackImages

/-!
  # The entry of runtime.concatstring2 on RV64

  This record lists the entry condition. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

/-- The entry condition of the concatenation of two strings without a
temporary buffer. -/
structure ConcatCall (p : Permissions) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64ConcatString2Base
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64ConcatString2Base btcdRV64ConcatString2 s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- There is no temporary buffer. -/
  fresh : s.regs 10 = 0
  /-- The first string can be read. -/
  first : Span p.readable (s.regs 11) (s.regs 12).toNat
  /-- The second string can be read. -/
  second : Span p.readable (s.regs 13) (s.regs 14).toNat

end BtcLean.Impl.ISA.RV64
