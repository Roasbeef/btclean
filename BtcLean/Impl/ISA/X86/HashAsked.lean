import BtcLean.Impl.ISA.X86.HashCalls
import BtcLean.Impl.ISA.X86.PayToHashDigest
import BtcLean.Impl.ISA.X86.ShaCalls

/-!
  # The calls of btcd's hash functions on x86-64

  btcd calls six hash functions. This module names the calls that the proofs about their code
  cover: the arguments are legal slices, and there are at least 1192 bytes of stack. Hash160
  needs that much, and the others need less.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A legal call of one of the hash functions. -/
inductive HashAsked (p : Permissions) (H : GoHeap) (s : State) : Prop where
  /-- Write appends a slice to the stream of a SHA-256 digest. -/
  | write {depth : Nat} {I : Word → Prop} {start : Memory} {msg input : List UInt8}
      (enter : GoEnter p H depth 40 btcdAMD64ShaWriteBase btcdAMD64ShaWrite I start s)
      (sink : GoSink p H ⟨s.regs 4, depth, 40⟩ I (s.regs 0) msg s.mem)
      (fits : msg.length + input.length < 2 ^ 61) (size : s.regs 1 = word input.length)
      (room : input.length ≤ (s.regs 7).toNat) (legal : (s.regs 7).toNat < 2 ^ 63)
      (source : Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 3) input.length)
      (clear : Clear [(s.regs 0, 120)] (s.regs 3) input.length)
      (deep : 1192 ≤ depth)
  /-- Sum with a nil prefix returns the digest of the stream in a new slice. -/
  | sum {depth : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8}
      (enter : GoEnter p H depth 40 btcdAMD64ShaSumBase btcdAMD64ShaSum I start s)
      (sink : GoSink p H ⟨s.regs 4, depth, 40⟩ I (s.regs 0) msg s.mem)
      (fits : msg.length < 2 ^ 61) (nil : s.regs 3 = 0 ∧ s.regs 1 = 0 ∧ s.regs 7 = 0)
      (room : H.charge 32 ≤ H.room s.mem) (deep : 1192 ≤ depth)
  /-- Sum256, sha1.Sum, Ripemd160 and Hash160 store the digest of a slice above the return
  address. -/
  | single {depth top n : Nat} {I : Word → Prop} {start : Memory}
      (entry : s.pc = btcdAMD64Sha256Base ∨ s.pc = btcdAMD64Ripemd160Base ∨
        s.pc = btcdAMD64Sha1SumBase ∨ s.pc = btcdAMD64Hash160Base)
      (slots : 56 ≤ top ∧ (s.pc = btcdAMD64Sha256Base → 64 ≤ top))
      (zero : s.regs 46 = 0 ∧ s.regs 47 = 0)
      (canonical : (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47)
      (frame : GoFrame p H ⟨s.regs 4, depth, top⟩ (s.regs 14) I start s.mem)
      (fits : n < 2 ^ 61) (size : s.regs 3 = word n) (room : n ≤ (s.regs 1).toNat)
      (legal : (s.regs 1).toNat < 2 ^ 63)
      (source : Source p H ⟨s.regs 4, depth, top⟩ s.mem (s.regs 0) n)
      (deep : 1192 ≤ depth)

/-- The entries of the six hash functions. -/
def hashEntries : List Word :=
  [btcdAMD64ShaWriteBase, btcdAMD64ShaSumBase, btcdAMD64Sha256Base, btcdAMD64Ripemd160Base,
    btcdAMD64Sha1SumBase, btcdAMD64Hash160Base]

/-- Execution is at one of them. -/
def HashEntry (s : State) : Prop := s.pc ∈ hashEntries

/-- A legal call is at one of them. -/
theorem HashAsked.entry {p : Permissions} {H : GoHeap} {s : State} (h : HashAsked p H s) :
    HashEntry s := by
  unfold HashEntry hashEntries
  cases h with
  | write enter => simp [enter.run.pc]
  | sum enter => simp [enter.run.pc]
  | single entry => rcases entry with pc | pc | pc | pc <;> simp [pc]

end BtcLean.Impl.ISA.X86
