import BtcLean.Impl.ISA.RV64.Hash160Call
import BtcLean.Impl.ISA.RV64.HashCalls
import BtcLean.Impl.ISA.RV64.ShaCalls

/-!
  # The calls of btcd's hash functions on RV64

  btcd calls six hash functions. This module names the calls that the proofs about their code
  cover: the arguments are legal slices, and there are at least 840 bytes of stack. Hash160 needs
  that much, and the others need less.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A legal call of one of the hash functions. -/
inductive HashAsked (p : Permissions) (H : GoHeap) (s : State) : Prop where
  /-- Write appends a slice to the stream of a SHA-256 digest. -/
  | write {depth : Nat} {I : Word → Prop} {start : Memory} {msg input : List UInt8}
      (enter : GoEnter p H depth 40 btcdRV64ShaWriteBase btcdRV64ShaWrite I start s)
      (sink : GoSink p H ⟨s.regs 2, depth, 40⟩ I (s.regs 10) msg s.mem)
      (fits : msg.length + input.length < 2 ^ 61) (size : s.regs 12 = word input.length)
      (room : input.length ≤ (s.regs 13).toNat) (legal : (s.regs 13).toNat < 2 ^ 63)
      (source : Source p H ⟨s.regs 2, depth, 40⟩ s.mem (s.regs 11) input.length)
      (clear : Clear [(s.regs 10, 120)] (s.regs 11) input.length)
      (deep : 840 ≤ depth)
  /-- Sum with a nil prefix returns the digest of the stream in a new slice. -/
  | sum {depth : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8}
      (enter : GoEnter p H depth 40 btcdRV64ShaSumBase btcdRV64ShaSum I start s)
      (sink : GoSink p H ⟨s.regs 2, depth, 40⟩ I (s.regs 10) msg s.mem)
      (fits : msg.length < 2 ^ 61) (nil : s.regs 11 = 0 ∧ s.regs 12 = 0 ∧ s.regs 13 = 0)
      (room : H.charge 32 ≤ H.room s.mem) (deep : 840 ≤ depth)
  /-- Sum256, sha1.Sum, Ripemd160 and Hash160 store the digest of a slice above the stack
  pointer of the caller. -/
  | single {depth top n : Nat} {I : Word → Prop} {start : Memory}
      (entry : s.pc = btcdRV64Sha256Base ∨ s.pc = btcdRV64Ripemd160Base ∨
        s.pc = btcdRV64Sha1SumBase ∨ s.pc = btcdRV64Hash160Base)
      (slots : 56 ≤ top ∧ (s.pc = btcdRV64Sha256Base → 64 ≤ top))
      (even : s.regs 1 &&& ~~~1 = s.regs 1)
      (frame : GoFrame p H ⟨s.regs 2, depth, top⟩ (s.regs 27) I start s.mem)
      (fits : n < 2 ^ 61) (size : s.regs 11 = word n) (room : n ≤ (s.regs 12).toNat)
      (legal : (s.regs 12).toNat < 2 ^ 63)
      (source : Source p H ⟨s.regs 2, depth, top⟩ s.mem (s.regs 10) n)
      (deep : 840 ≤ depth)

end BtcLean.Impl.ISA.RV64
