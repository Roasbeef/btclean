import BtcLean.Impl.ISA.GoHeap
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
  /-- The bytes are in use and can be read. -/
  input : Span (H.Safe (s.regs 2) s.mem) (s.regs 10) bytes.length ∧
    Span p.readable (s.regs 10) bytes.length
  /-- The memory holds the list. -/
  contents : ∀ i (hi : i < bytes.length), s.mem (s.regs 10 + word i) = bytes[i].toBitVec
  /-- The caller leaves room for the result and for the spilled arguments. -/
  spill : Span p.writable (s.regs 2 + word 8) 48 ∧ Span p.readable (s.regs 2 + word 8) 48
  /-- The input lies outside that room. -/
  apart : DisjointRead (s.regs 2 + word 8) 48 (s.regs 10) bytes.length
  /-- The stack is aligned. -/
  aligned : (s.regs 2).toNat % 8 = 0
  /-- The stack has room for the callee. -/
  stack : H.floor + depth ≤ (s.regs 2).toNat ∧ Span p.readable (s.regs 27 + 16) 8 ∧
    (readLE s.mem (s.regs 27 + 16) 8).toNat + depth ≤ (s.regs 2).toNat

end BtcLean.Impl.ISA.RV64
