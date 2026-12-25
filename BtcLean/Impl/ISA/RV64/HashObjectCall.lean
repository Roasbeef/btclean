import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackImages

/-!
  # The entry of the Go allocation of a 20-byte array on RV64

  OP_HASH160 asks runtime.newobject for the array that holds its result. This
  record describes the call. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

/-- The entry condition of the allocation of one 20-byte digest. -/
structure HashObjectCall (p : Permissions) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64NewObjectBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64NewObjectBase btcdRV64NewObject s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The type is the linked descriptor of a 20-byte array. -/
  type : s.regs 10 = btcdRV64DigestTypeBase ∧
    Mapped btcdRV64DigestTypeBase btcdRV64DigestType s.mem
  /-- The descriptor can be read. -/
  read : Span p.readable btcdRV64DigestTypeBase btcdRV64DigestType.size

end BtcLean.Impl.ISA.RV64
