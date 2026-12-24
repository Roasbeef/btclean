import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.ExecuteSigningBuffer
import BtcLean.Impl.ISA.RV64.ExecuteSigningSingle
import BtcLean.Impl.ISA.RV64.GoSlice

/-!
  # The entry of the Go allocation of a 32-byte array

  calcSignatureHash asks runtime.newobject for the array that holds its
  digest.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of the allocation of one digest. -/
structure ObjectCall (p : Permissions) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64NewObjectBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64NewObjectBase btcdRV64NewObject s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The type is the linked descriptor of a 32-byte array. -/
  type : s.regs 10 = btcdRV64SingleTypeBase ∧
    Mapped btcdRV64SingleTypeBase btcdRV64SingleType s.mem
  /-- The descriptor can be read. -/
  read : Span p.readable btcdRV64SingleTypeBase btcdRV64SingleType.size

end BtcLean.Impl.ISA.RV64
