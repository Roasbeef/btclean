import BtcLean.Impl.ISA.GoFrame
import BtcLean.Impl.ISA.RV64.DoubleHashInput
import BtcLean.Impl.ISA.Spend.BodyFull

/-!
  # The entry of the RV64 double hash

  calcSignatureHash passes a closure to DoubleHashRaw. The closure writes the
  stripped serialization of the edited copy and the hash type to a SHA-256
  writer.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend.TxRead
open BtcLean.Serialize

/-- The state at the entry, with everything that the call relies on. -/
structure Entry (p : Permissions) (H : GoHeap) (S : Service) (c : Call) (hashType : UInt32)
    (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64DoubleHashRawBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The closure argument. -/
  arg : s.regs 10 = c.closure
  /-- The stack is aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The stack below the caller, the result slot and the argument slot can be
  written. -/
  write : Span p.writable (c.sp - word S.depth) (S.depth + 48)
  /-- They can be read. -/
  read : Span p.readable (c.sp - word S.depth) (S.depth + 48)
  /-- The runtime's records lie elsewhere. -/
  records : ∀ x, H.records x → S.depth + 48 ≤ (x - (c.sp - word S.depth)).toNat
  /-- The result slot and the argument slot are safe. -/
  area : Span (H.Safe c.sp s.mem) c.sp 48
  /-- The whole stack counts as in use. -/
  whole : ∀ x : Word, H.floor ≤ x.toNat → x.toNat < c.sp.toNat → H.live s.mem x
  /-- The stack bound of the goroutine can be read. -/
  guard : (c.thread + 16).toNat % 8 = 0 ∧ Span (Input p H S c s.mem) (c.thread + 16) 8
  /-- The stack below the caller belongs to the goroutine. -/
  deep : H.floor + S.depth ≤ c.sp.toNat
  /-- The stack has room. -/
  bound : (readLE s.mem (c.thread + 16) 8).toNat + S.depth ≤ c.sp.toNat
  /-- The byte that the hash functions set. -/
  mark : H.marks → H.Marked p c.thread (readLE s.mem (c.thread + 16) 8).toNat
  /-- The write barrier flag can be read and is off. -/
  barrier : Span (Input p H S c s.mem) btcdRV64Barrier 4 ∧ readLE s.mem btcdRV64Barrier 4 = 0
  /-- The code and the constants are in place. -/
  image : ∀ x, S.image x → Input p H S c s.mem x ∧ s.mem x = S.bytes x
  /-- The closure can be read. -/
  closure : c.closure.toNat % 8 = 0 ∧ Span (Input p H S c s.mem) c.closure 20
  /-- The closure holds its code, the copy and the hash type. -/
  captured : readLE s.mem c.closure 8 = btcdRV64CalcSignatureHashFuncBase ∧
    readLE s.mem (c.closure + 8) 8 = c.work ∧
    readLE s.mem (c.closure + 16) 4 = hashType.toBitVec.zeroExtend 64
  /-- The copy can be read. -/
  tx : Spans (Input p H S c s.mem) s.mem c.work
  /-- Its parts are aligned. -/
  lined : Aligned s.mem c.work
  /-- Its scripts fit their capacities. -/
  full : Full s.mem c.work
  /-- Its serialization is shorter than 4 GiB. -/
  short : (Codec.encode (body s.mem c.work)).length < 2 ^ 32
  /-- The heap has room. -/
  room : S.fee ≤ H.room s.mem

end BtcLean.Impl.ISA.RV64.Digest
