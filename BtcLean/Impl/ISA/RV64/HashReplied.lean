import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.RV64.HashAsked
import BtcLean.Impl.ISA.ShaStreamSum

/-!
  # The replies of btcd's hash functions on RV64

  Checked claims:
  * The record names the result and the effect of each function.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The bytes of a slice, given by two registers. -/
def sliced (s : State) (a n : Nat) : List UInt8 := ShaReply.argument s.mem (s.regs a) (s.regs n)

/-- The function has stored the `n` bytes of `digest` above the stack pointer of the caller. It
used `k` bytes there. -/
def Stamped (p : Permissions) (H : GoHeap) (k n : Nat) (digest : List UInt8) (s t : State) :
    Prop :=
  ShaReply.argument t.mem (s.regs 2 + 8) (word n) = digest ∧
    GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, k)] 0 s.mem t.mem

/-- The return of a hash function. -/
structure HashReplied (p : Permissions) (H : GoHeap) (s t : State) : Prop where
  /-- Execution goes on after the call. -/
  back : Back s t
  /-- Only writable bytes and records of the runtime change. -/
  fixed : ∀ x, ¬p.writable x → ¬H.records x → t.mem x = s.mem x
  /-- Write returns a nil error, and the digest covers the new bytes, too. -/
  write : s.pc = btcdRV64ShaWriteBase → (t.regs 11 = 0 ∧ t.regs 12 = 0) ∧
    (∀ msg, ShaStream.At s.mem (s.regs 10) msg → msg.length + (s.regs 12).toNat < 2 ^ 61 →
      ShaStream.At t.mem (s.regs 10) (msg ++ sliced s 11 12)) ∧
    GoEffect p writerAssert H (s.regs 2) [(s.regs 10, 120), (s.regs 2 + 8, 32)] 0 s.mem t.mem
  /-- Sum returns the hash in a new slice. -/
  sum : s.pc = btcdRV64ShaSumBase → t.regs 11 = 32 ∧
    (32 ≤ (t.regs 12).toNat ∧ (t.regs 12).toNat < 2 ^ 63) ∧ Span p.readable (t.regs 10) 32 ∧
    (∀ i, i < 32 → ¬H.live s.mem (t.regs 10 + word i)) ∧
    (∀ i, i < 32 → H.live t.mem (t.regs 10 + word i)) ∧
    ShaReply.argument t.mem (t.regs 10) 32 = ShaStream.finish s.mem (s.regs 10) ∧
    GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 32)] (H.charge 32) s.mem t.mem
  /-- Sum256 stores the SHA-256 hash of its argument. -/
  sha256 : s.pc = btcdRV64Sha256Base →
    Stamped p H 56 32 (Sha256.sha256 (sliced s 10 11)) s t
  /-- scriptcrypto.Ripemd160 stores the RIPEMD-160 hash. -/
  ripemd160 : s.pc = btcdRV64Ripemd160Base →
    Stamped p H 48 20 (Ripemd160.ripemd160 (sliced s 10 11)) s t
  /-- crypto/sha1.Sum stores the SHA-1 hash. -/
  sha1 : s.pc = btcdRV64Sha1SumBase →
    Stamped p H 48 20 (Sha1.sha1 (sliced s 10 11)) s t
  /-- scriptcrypto.Hash160 stores the RIPEMD-160 hash of the SHA-256 hash. -/
  hash160 : s.pc = btcdRV64Hash160Base →
    Stamped p H 48 20 (Hash160.hash160 (sliced s 10 11)) s t

/-- The assertion cache stays valid. -/
theorem HashReplied.cached {p : Permissions} {H : GoHeap} {s t : State} (h : HashReplied p H s t)
    (ask : HashAsked p H s) (cache : writerAssert.Cached p H s.mem) :
    writerAssert.Cached p H t.mem := by
  cases ask with
  | write enter => exact (h.write enter.pc).2.2.cached cache
  | sum enter =>
    obtain ⟨-, -, -, -, -, -, effect⟩ := h.sum enter.pc
    exact effect.cached cache
  | single entry =>
    rcases entry with pc | pc | pc | pc
    · exact (h.sha256 pc).2.cached cache
    · exact (h.ripemd160 pc).2.cached cache
    · exact (h.sha1 pc).2.cached cache
    exact (h.hash160 pc).2.cached cache

/-- The six functions as a library. A call is legal if the proofs about the code cover it. -/
def hashing (p : Permissions) (H : GoHeap) : Library := ⟨HashAsked p H, HashReplied p H⟩

end BtcLean.Impl.ISA.RV64
