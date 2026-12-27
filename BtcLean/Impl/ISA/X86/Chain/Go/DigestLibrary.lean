import BtcLean.Impl.ISA.X86.Chain.Go.Returned
import BtcLean.Impl.ISA.X86.Chain.Go.Ready

/-!
  # The hash function of the Go library that btcd calls on x86-64

  The field is the theorem that a proof of the machine code of the function would
  give. The address is that of the linked binary.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function `Sum256` of the package `crypto/sha256`. -/
structure DigestLibrary (G : Program) : Prop where
  /-- `Sum256` hashes the slice in RAX, RBX and RCX once. The result lies on the
  stack. -/
  sum256 : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (bytes : List UInt8),
    Ready G S r m [(r 4 + 8#64, 56)] [(r 0, bytes.length)] G.deep G.fee →
    r 3 = BitVec.ofNat 64 bytes.length → bytes.length < 2 ^ 32 →
    Shown (reads G.p) 1 (r 0, bytes.length) → Symbolic.Bytes m (r 0) bytes →
    Leads G.p G.lib ⟨0x587d20#64, r, f, m, fs⟩
      (Returned G ⟨0x587d20#64, r, f, m, fs⟩ [(r 4 + 8#64, 56)] G.fee fun _ heap =>
        Symbolic.Bytes heap (r 4 + 8#64) (Sha256.sha256 bytes))

end BtcLean.Impl.ISA.X86.Go
