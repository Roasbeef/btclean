import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.StackImages

/-!
  # The SHA-256 calls of the Go signature hashes on RV64

  The signature hashes use the methods Write and Sum of a SHA-256 digest, the
  function Sum256, and the assertion that turns the digest into an io.Writer.
  Their own code stays outside the proof. This module states what each call
  needs and what it does.

  Checked claims:
  * The contract names the exact registers, ranges and results of each call.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the four calls. Each call may use `depth` bytes of
stack, and the calls that allocate take at most `fee` from the heap. -/
structure ShaCalls (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) : Prop where
  /-- Write appends a slice to the stream of the digest. -/
  write : ∀ (I : Word → Prop) (start : Memory) (msg input : List UInt8) (s : State),
    GoEnter p H depth 40 btcdRV64ShaWriteBase btcdRV64ShaWrite I start s →
    GoSink p H ⟨s.regs 2, depth, 40⟩ I (s.regs 10) msg s.mem →
    msg.length + input.length < 2 ^ 61 →
    s.regs 12 = word input.length → input.length ≤ (s.regs 13).toNat →
    (s.regs 13).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 2, depth, 40⟩ s.mem (s.regs 11) input.length →
    Clear [(s.regs 10, 120)] (s.regs 11) input.length →
    ShaReply.argument s.mem (s.regs 11) (s.regs 12) = input →
    Answers lib s fun t => Back s t ∧ ShaStream.At t.mem (s.regs 10) (msg ++ input) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 10, 120), (s.regs 2 + 8, 32)] 0 s.mem t.mem
  /-- Sum with a nil prefix returns the digest of the stream in a new slice. -/
  sum : ∀ (I : Word → Prop) (start : Memory) (msg : List UInt8) (s : State),
    GoEnter p H depth 40 btcdRV64ShaSumBase btcdRV64ShaSum I start s →
    GoSink p H ⟨s.regs 2, depth, 40⟩ I (s.regs 10) msg s.mem → msg.length < 2 ^ 61 →
    s.regs 11 = 0 ∧ s.regs 12 = 0 ∧ s.regs 13 = 0 → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ t.regs 11 = 32 ∧
      (32 ≤ (t.regs 12).toNat ∧ (t.regs 12).toNat < 2 ^ 63) ∧
      Span p.readable (t.regs 10) 32 ∧
      (∀ i, i < 32 → ¬H.live s.mem (t.regs 10 + word i)) ∧
      (∀ i, i < 32 → H.live t.mem (t.regs 10 + word i)) ∧
      ShaReply.argument t.mem (t.regs 10) 32 = Sha256.sha256 msg ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 32)] fee s.mem t.mem
  /-- Sum256 stores the digest of a slice above the caller's stack pointer. -/
  single : ∀ (I : Word → Prop) (start : Memory) (input : List UInt8) (s : State),
    GoEnter p H depth 64 btcdRV64Sha256Base btcdRV64Sha256 I start s →
    input.length < 2 ^ 61 → s.regs 11 = word input.length →
    input.length ≤ (s.regs 12).toNat → (s.regs 12).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 2, depth, 64⟩ s.mem (s.regs 10) input.length →
    ShaReply.argument s.mem (s.regs 10) (s.regs 11) = input →
    Answers lib s fun t => Back s t ∧
      ShaReply.argument t.mem (s.regs 2 + 8) 32 = Sha256.sha256 input ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 56)] 0 s.mem t.mem
  /-- The assertion returns the method table of the digest. It may also
  install a new cache. -/
  assertion : ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 24 btcdRV64TypeAssertBase btcdRV64TypeAssert I start s →
    s.regs 10 ∈ writerAssert.cells → s.regs 11 = btcdRV64ShaDigestPointerTypeBase →
    writerAssert.Cached p H s.mem → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ writerAssert.Table p H t.mem (t.regs 10) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 16)] fee s.mem t.mem

end BtcLean.Impl.ISA.RV64
