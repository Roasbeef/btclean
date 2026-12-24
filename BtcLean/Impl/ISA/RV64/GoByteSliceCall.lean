import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.SpendImages

/-!
  # The entry of the Go byte-slice allocation

  runtime.makeslice takes an element type, a length and a capacity.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of an allocation of bytes. -/
structure SliceCall (p : Permissions) (cap : Nat) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64MakeSliceBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The element type is the linked descriptor of the byte type. -/
  type : s.regs 10 = btcdRV64ByteTypeBase ∧ Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem
  /-- The descriptor can be read. -/
  read : Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size
  /-- The slice starts empty. -/
  empty : s.regs 11 = 0
  /-- The requested capacity. -/
  size : s.regs 12 = word cap ∧ cap < 2 ^ 63

end BtcLean.Impl.ISA.RV64
