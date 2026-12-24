import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.Spend.BodySpan

/-!
  # The interface of the RV64 double hash of a signing copy

  calcSignatureHash passes a closure to DoubleHashRaw. The closure writes the
  stripped serialization of the edited copy and the hash type to a SHA-256
  writer. DoubleHashRaw hashes the digest again and puts the result into the
  caller's frame. This module states the condition of one call and its result,
  at arbitrary addresses.

  Checked claims:
  * The interface names the bytes that the call may read, must leave alone and
    may write.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend.TxRead
open BtcLean.Serialize

/-- What the hash call needs from the machine around it. -/
structure Service where
  /-- The depth of the stack that the call and its callees use. -/
  depth : Nat
  /-- What the call takes from the heap. -/
  fee : Nat
  /-- The addresses of its code and constants. -/
  image : Word → Prop
  /-- The contents of its code and constants. -/
  bytes : Word → BitVec 8

/-- The addresses of one call. -/
structure Call where
  /-- The caller's stack pointer. -/
  sp : Word
  /-- The current goroutine. -/
  thread : Word
  /-- The return link. -/
  back : Word
  /-- The closure. -/
  closure : Word
  /-- The edited transaction. -/
  work : Word

/-- A byte that the call reads, or must leave alone. It lies outside the stack
below the caller, the result slot and the argument slot. -/
structure Input (p : Permissions) (H : GoHeap) (S : Service) (c : Call) (m : Memory) (x : Word) :
    Prop where
  /-- The byte can be read. -/
  read : p.readable x
  /-- It lies outside the ranges that the call writes on the stack. -/
  away : S.depth + 48 ≤ (x - (c.sp - word S.depth)).toNat
  /-- A runtime call leaves it alone. -/
  safe : H.Safe c.sp m x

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
  /-- The stack has room. -/
  bound : (readLE s.mem (c.thread + 16) 8).toNat + S.depth ≤ c.sp.toNat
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
  /-- The heap has room. -/
  room : S.fee ≤ H.room s.mem

/-- The state after the return. -/
structure Reply (H : GoHeap) (S : Service) (c : Call) (hashType : UInt32) (m : Memory)
    (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The result slot holds the double SHA-256 of the copy and the hash type. -/
  digest : ShaReply.argument t.mem (c.sp + 8) 32 =
    (Script.Sighash.digest (Codec.encode (body m c.work) ++ Codec.encode hashType)).val
  /-- At most the fee was taken from the heap. -/
  grown : H.Grown S.fee m t.mem
  /-- Safe bytes outside the result slot and the argument slot are unchanged. -/
  kept : ∀ x, H.Safe c.sp m x → 40 ≤ (x - (c.sp + 8)).toNat → t.mem x = m x

/-- The library runs every admitted call to such a return. -/
def Hashes (p : Permissions) (lib : Library) (H : GoHeap) (S : Service) : Prop :=
  ∀ (c : Call) (hashType : UInt32) (s : State), Entry p H S c hashType s →
    Served p lib (Reply H S c hashType s.mem) s

end BtcLean.Impl.ISA.RV64.Digest
