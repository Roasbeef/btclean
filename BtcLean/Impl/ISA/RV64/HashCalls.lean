import BtcLean.Crypto.Ripemd160
import BtcLean.Crypto.Sha1
import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackImages

/-!
  # The library calls of the hash opcodes on RV64

  The hash opcodes call crypto/sha1.Sum, scriptcrypto.Ripemd160 and
  runtime.newobject for an array of 32 bytes. Their own code stays outside the
  proof. This module states what each call needs and what it does.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the three calls. Each call may use `depth` bytes of
stack, and the hash functions take at most `fee` from the heap. -/
structure HashCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) : Prop where
  /-- The allocator returns a new array of 32 bytes. -/
  create : ∀ (I : Word → Prop) (start : Memory) (d : Nat) (s : State),
    GoEnter p H d 64 btcdRV64NewObjectBase btcdRV64NewObject I start s →
    s.regs 10 = btcdRV64Bytes32TypeBase →
    Constant p I start (btcdRV64Bytes32TypeBase, btcdRV64Bytes32Type) →
    H.charge 32 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ Span p.readable (t.regs 10) 32 ∧
      Span p.writable (t.regs 10) 32 ∧ (∀ i, i < 32 → ¬H.live s.mem (t.regs 10 + word i)) ∧
      (∀ i, i < 32 → H.live t.mem (t.regs 10 + word i)) ∧
      GoSpent H (s.regs 2) [(s.regs 2 + word 8, 8)] (H.charge 32) s.mem t.mem
  /-- scriptcrypto.Ripemd160 stores the digest of a slice above the caller's
  stack pointer. -/
  ripemd : ∀ (I : Word → Prop) (start : Memory) (input : List UInt8) (s : State),
    GoEnter p H depth 64 btcdRV64Ripemd160Base btcdRV64Ripemd160 I start s →
    input.length ≤ 520 → s.regs 11 = word input.length →
    input.length ≤ (s.regs 12).toNat → (s.regs 12).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 2, depth, 64⟩ s.mem (s.regs 10) input.length →
    ShaReply.argument s.mem (s.regs 10) (s.regs 11) = input → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧
      ShaReply.argument t.mem (s.regs 2 + word 8) 20 = Ripemd160.ripemd160 input ∧
      GoSpent H (s.regs 2) [(s.regs 2 + word 8, 56)] fee s.mem t.mem
  /-- crypto/sha1.Sum does the same with SHA-1. -/
  sha1 : ∀ (I : Word → Prop) (start : Memory) (input : List UInt8) (s : State),
    GoEnter p H depth 64 btcdRV64Sha1SumBase btcdRV64Sha1Sum I start s →
    input.length ≤ 520 → s.regs 11 = word input.length →
    input.length ≤ (s.regs 12).toNat → (s.regs 12).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 2, depth, 64⟩ s.mem (s.regs 10) input.length →
    ShaReply.argument s.mem (s.regs 10) (s.regs 11) = input → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧
      ShaReply.argument t.mem (s.regs 2 + word 8) 20 = Sha1.sha1 input ∧
      GoSpent H (s.regs 2) [(s.regs 2 + word 8, 56)] fee s.mem t.mem

end BtcLean.Impl.ISA.RV64
