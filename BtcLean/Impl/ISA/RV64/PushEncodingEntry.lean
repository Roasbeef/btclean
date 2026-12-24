import BtcLean.Impl.ISA.RV64.PushEncodingCall

/-!
  # The entry of RV64 pushEncoding

  btcd builds the push of a signature before it removes it from the script.
  This module states the condition of that call.
-/

namespace BtcLean.Impl.ISA.RV64.Push

open BtcLean.Script (pushEncoding)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

/-- The state at the entry, with everything that the call relies on. -/
structure Entry (p : Permissions) (H : GoHeap) (c : Call) (sig : List UInt8) (s : State) :
    Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64PushEncodingBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp + 88
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The signature slice. Its capacity is not used. -/
  slice : s.regs 10 = c.src ∧ s.regs 11 = word sig.length
  /-- The frame is aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The frame and the argument slots can be written. -/
  write : Span p.writable c.sp 112
  /-- They can be read. -/
  read : Span p.readable c.sp 112
  /-- They are in use, and an allocation leaves them alone. -/
  area : Span (H.Safe c.sp s.mem) c.sp 112
  /-- The runtime's records lie elsewhere. -/
  records : ∀ x, H.records x → 112 ≤ (x - c.sp).toNat
  /-- The stack bound of the goroutine can be read. -/
  guard : DataAccess p.readable (c.thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE s.mem (c.thread + 16) 8).toNat < (c.sp + 88).toNat
  /-- The signature can be read. -/
  source : Span p.readable c.src sig.length
  /-- It lies outside the frame. -/
  apart : DisjointRead c.sp 112 c.src sig.length
  /-- An allocation leaves it alone. -/
  owned : Span (H.Safe c.sp s.mem) c.src sig.length
  /-- The slice holds the signature. -/
  bytes : Stored c.src sig s.mem
  /-- The signature is within the element limit. -/
  limit : sig.length ≤ 520
  /-- The byte type descriptor is loaded and readable. -/
  type : Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem ∧
    Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size ∧
    DisjointRead c.sp 112 btcdRV64ByteTypeBase btcdRV64ByteType.size
  /-- The code is executable and loaded, and an allocation leaves it alone. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size ∧ Span (H.Safe c.sp s.mem) t.1 t.2.size ∧
    Mapped t.1 t.2 s.mem
  /-- There is room for the push. -/
  room : H.charge (pushEncoding sig).length ≤ H.room s.mem

end BtcLean.Impl.ISA.RV64.Push
