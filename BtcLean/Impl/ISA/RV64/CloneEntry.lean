import BtcLean.Impl.ISA.RV64.CloneInput

/-!
  # The entry of RV64 shallowCopyTx

  btcd copies a transaction before it edits it for the legacy signature hash.
  This module states the condition of that call at arbitrary addresses.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (rowAt)
open BtcLean.Impl.ISA.Spend.TxRead

/-- The state at the entry, with everything that the call relies on. -/
structure Entry (p : Permissions) (H : GoHeap) (c : Call) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64ShallowCopyTxBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp + 232
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The transaction argument. -/
  arg : s.regs 10 = c.tx
  /-- The frame is aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The frame and the argument slot can be written. -/
  write : Span p.writable c.sp 248
  /-- They can be read. -/
  read : Span p.readable c.sp 248
  /-- They are in use, and an allocation leaves them alone. -/
  area : Span (H.Safe c.sp s.mem) c.sp 248
  /-- The runtime's records lie elsewhere. -/
  records : ∀ x, H.records x → 248 ≤ (x - c.sp).toNat
  /-- The whole stack counts as in use. -/
  whole : ∀ x : Word, H.floor ≤ x.toNat → x.toNat < c.sp.toNat → H.live s.mem x
  /-- The transaction can be read. -/
  tx : Spans (Input p H c s.mem) s.mem c.tx
  /-- Its parts are aligned. -/
  lined : Aligned s.mem c.tx
  /-- The stack bound of the goroutine can be read. -/
  guard : (c.thread + 16).toNat % 8 = 0 ∧ Span (Input p H c s.mem) (c.thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE s.mem (c.thread + 16) 8).toNat < (c.sp + 128).toNat
  /-- The write barrier flag can be read and is off. -/
  barrier : Span (Input p H c s.mem) btcdRV64Barrier 4 ∧ readLE s.mem btcdRV64Barrier 4 = 0
  /-- The type descriptors are loaded. -/
  types : ∀ t ∈ types, Span (Input p H c s.mem) t.1 t.2.size ∧ Mapped t.1 t.2 s.mem
  /-- The code is executable and loaded. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size ∧ Span (H.Safe c.sp s.mem) t.1 t.2.size ∧
    Mapped t.1 t.2 s.mem
  /-- The heap has room for the copy. -/
  room : cost H s.mem c.tx ≤ H.room s.mem

end BtcLean.Impl.ISA.RV64.Clone
