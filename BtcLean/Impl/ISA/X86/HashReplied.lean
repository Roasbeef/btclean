import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.ShaStreamSum
import BtcLean.Impl.ISA.X86.HashAsked

/-!
  # The replies of btcd's hash functions on x86-64

  Checked claims:
  * The record names the result and the effect of each function.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The bytes of a slice, given by two registers. -/
def sliced (s : State) (a n : Nat) : List UInt8 := ShaReply.argument s.mem (s.regs a) (s.regs n)

/-- The function has stored the `n` bytes of `digest` above the return address. It used `k`
bytes there. -/
def Stamped (p : Permissions) (H : GoHeap) (k n : Nat) (digest : List UInt8) (s t : State) :
    Prop :=
  ShaReply.argument t.mem (s.regs 4 + 8) (word n) = digest ∧
    GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, k)] 0 s.mem t.mem

/-- The return of a hash function. -/
structure HashReplied (p : Permissions) (H : GoHeap) (s t : State) : Prop where
  /-- Execution goes on after the call. -/
  back : Back s t
  /-- The thread base and the direction flag are the same. -/
  still : t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48
  /-- Only writable bytes and records of the runtime change. -/
  fixed : ∀ x, ¬p.writable x → ¬H.records x → t.mem x = s.mem x
  /-- Write returns a nil error, and the digest covers the new bytes, too. -/
  write : s.pc = btcdAMD64ShaWriteBase → (t.regs 3 = 0 ∧ t.regs 1 = 0) ∧
    (∀ msg, ShaStream.At s.mem (s.regs 0) msg → msg.length + (s.regs 1).toNat < 2 ^ 61 →
      ShaStream.At t.mem (s.regs 0) (msg ++ sliced s 3 1)) ∧
    GoEffect p writerAssert H (s.regs 4) [(s.regs 0, 120), (s.regs 4 + 8, 32)] 0 s.mem t.mem
  /-- Sum returns the hash in a new slice. -/
  sum : s.pc = btcdAMD64ShaSumBase → t.regs 3 = 32 ∧
    (32 ≤ (t.regs 1).toNat ∧ (t.regs 1).toNat < 2 ^ 63) ∧ Span p.readable (t.regs 0) 32 ∧
    (∀ i, i < 32 → ¬H.live s.mem (t.regs 0 + word i)) ∧
    (∀ i, i < 32 → H.live t.mem (t.regs 0 + word i)) ∧
    ShaReply.argument t.mem (t.regs 0) 32 = ShaStream.finish s.mem (s.regs 0) ∧
    GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] (H.charge 32) s.mem t.mem
  /-- Sum256 stores the SHA-256 hash of its argument. -/
  sha256 : s.pc = btcdAMD64Sha256Base →
    Stamped p H 56 32 (Sha256.sha256 (sliced s 0 3)) s t
  /-- scriptcrypto.Ripemd160 stores the RIPEMD-160 hash. -/
  ripemd160 : s.pc = btcdAMD64Ripemd160Base →
    Stamped p H 48 20 (Ripemd160.ripemd160 (sliced s 0 3)) s t
  /-- crypto/sha1.Sum stores the SHA-1 hash. -/
  sha1 : s.pc = btcdAMD64Sha1SumBase →
    Stamped p H 48 20 (Sha1.sha1 (sliced s 0 3)) s t
  /-- scriptcrypto.Hash160 stores the RIPEMD-160 hash of the SHA-256 hash. -/
  hash160 : s.pc = btcdAMD64Hash160Base →
    Stamped p H 48 20 (Hash160.hash160 (sliced s 0 3)) s t

/-- The six functions as a library. A call is legal if the proofs about the code cover it. -/
def hashing (p : Permissions) (H : GoHeap) : Library := ⟨HashAsked p H, HashReplied p H⟩

end BtcLean.Impl.ISA.X86
