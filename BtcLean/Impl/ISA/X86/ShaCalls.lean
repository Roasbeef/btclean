import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.X86.GoCapacity
import BtcLean.Impl.ISA.StackImages

/-!
  # The SHA-256 calls of the Go signature hashes on x86-64

  The signature hashes use the methods Write and Sum of a SHA-256 digest, the
  function Sum256, and the assertion that turns the digest into an io.Writer.
  Their own code stays outside the proof. This module states what each call
  needs and what it does.

  Checked claims:
  * The contract names the exact registers, ranges and results of each call. The capacity of a
    slice is one that Go can have.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the four calls. Each call may use `depth` bytes of
stack, and the calls that allocate take at most `fee` from the heap. -/
structure ShaCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) : Prop where
  /-- Write appends a slice to the stream of the digest. -/
  write : ∀ (I : Word → Prop) (start : Memory) (msg input : List UInt8) (s : State),
    GoEnter p H depth 40 btcdAMD64ShaWriteBase btcdAMD64ShaWrite I start s →
    GoSink p H ⟨s.regs 4, depth, 40⟩ I (s.regs 0) msg s.mem →
    msg.length + input.length < 2 ^ 61 →
    s.regs 1 = word input.length →
    input.length ≤ (s.regs 7).toNat ∧ (s.regs 7).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 3) input.length →
    Clear [(s.regs 0, 120)] (s.regs 3) input.length →
    ShaReply.argument s.mem (s.regs 3) (s.regs 1) = input →
    Answers lib s fun t => Back s t ∧ ShaStream.At t.mem (s.regs 0) (msg ++ input) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 0, 120), (s.regs 4 + 8, 32)] 0 s.mem t.mem
  /-- Sum with a nil prefix returns the digest of the stream in a new slice. -/
  sum : ∀ (I : Word → Prop) (start : Memory) (msg : List UInt8) (s : State),
    GoEnter p H depth 40 btcdAMD64ShaSumBase btcdAMD64ShaSum I start s →
    GoSink p H ⟨s.regs 4, depth, 40⟩ I (s.regs 0) msg s.mem → msg.length < 2 ^ 61 →
    s.regs 3 = 0 ∧ s.regs 1 = 0 ∧ s.regs 7 = 0 → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 3 = 32 ∧
      (32 ≤ (t.regs 1).toNat ∧ (t.regs 1).toNat < 2 ^ 63) ∧
      Span p.readable (t.regs 0) 32 ∧
      (∀ i, i < 32 → ¬H.live s.mem (t.regs 0 + word i)) ∧
      (∀ i, i < 32 → H.live t.mem (t.regs 0 + word i)) ∧
      ShaReply.argument t.mem (t.regs 0) 32 = Sha256.sha256 msg ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] fee s.mem t.mem
  /-- Sum256 stores the digest of a slice above the caller's stack pointer. -/
  single : ∀ (I : Word → Prop) (start : Memory) (input : List UInt8) (s : State),
    GoEnter p H depth 64 btcdAMD64Sha256Base btcdAMD64Sha256 I start s →
    input.length < 2 ^ 61 → s.regs 3 = word input.length →
    input.length ≤ (s.regs 1).toNat ∧ (s.regs 1).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 4, depth, 64⟩ s.mem (s.regs 0) input.length →
    ShaReply.argument s.mem (s.regs 0) (s.regs 3) = input →
    Answers lib s fun t => Back s t ∧
      ShaReply.argument t.mem (s.regs 4 + 8) 32 = Sha256.sha256 input ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 56)] 0 s.mem t.mem
  /-- The assertion returns the method table of the digest. It may also
  install a new cache. -/
  assertion : ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 24 btcdAMD64TypeAssertBase btcdAMD64TypeAssert I start s →
    s.regs 0 ∈ writerAssert.cells → s.regs 3 = btcdAMD64ShaDigestPointerTypeBase →
    writerAssert.Cached p H s.mem → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ writerAssert.Table p H t.mem (t.regs 0) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] fee s.mem t.mem

end BtcLean.Impl.ISA.X86
