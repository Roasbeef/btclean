import BtcLean.Impl.ISA.RV64.DoubleHashEntry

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
