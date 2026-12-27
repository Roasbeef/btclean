import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackImages

/-!
  # The entry of scriptcrypto.Hash160 on RV64

  OP_HASH160 passes the slice that it removed from the main stack. This record
  describes the call. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of Hash160 on the byte list `bytes`. -/
structure Hash160Call (p : Permissions) (H : GoHeap) (bytes : List UInt8) (depth : Nat)
    (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64Hash160Base
  /-- The code is loaded. -/
  loaded : Mapped btcdRV64Hash160Base btcdRV64Hash160 s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The slice has the length of the list, and a legal capacity. -/
  size : s.regs 11 = word bytes.length ∧ bytes.length ≤ (s.regs 12).toNat ∧
    (s.regs 12).toNat < 2 ^ 63
  /-- The hash functions count the bits of the list in 64 bits. -/
  small : bytes.length < 2 ^ 61
  /-- The stack has room for the callee, for the result and for the spilled arguments. -/
  frame : ∃ I start, GoFrame p H ⟨s.regs 2, depth, 56⟩ (s.regs 27) I start s.mem
  /-- The bytes are in use, they can be read, and they lie outside that room. -/
  source : Source p H ⟨s.regs 2, depth, 56⟩ s.mem (s.regs 10) bytes.length
  /-- The memory holds the list. -/
  contents : ∀ i (hi : i < bytes.length), s.mem (s.regs 10 + word i) = bytes[i].toBitVec

end BtcLean.Impl.ISA.RV64
