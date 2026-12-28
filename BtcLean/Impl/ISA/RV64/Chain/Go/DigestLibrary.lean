import BtcLean.Impl.ISA.RV64.Chain.Go.Call

/-!
  # The hash function of the Go library that btcd calls

  The field is the theorem that a proof of the machine code of the function would
  give. The address is that of the linked binary.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function `Sum256` of the package `crypto/sha256`. -/
structure DigestLibrary (G : Program) : Prop where
  /-- `Sum256` hashes the slice in X10, X11 and X12 once. The result lies on the
  stack. -/
  sum256 : ∀ (S : Given) (r : Nat → Word) (m : Memory) (bytes : List UInt8),
    Ready G S r m [(r 2 + 8#64, 56)] [(r 10, bytes.length)] G.deep G.fee →
    r 11 = BitVec.ofNat 64 bytes.length → bytes.length < 2 ^ 32 →
    Shown G.p.readable 1 (r 10, bytes.length) → Symbolic.Bytes m (r 10) bytes →
    Leads G.p G.lib ⟨0x13e500#64, r, m⟩
      (Returned G ⟨0x13e500#64, r, m⟩ [(r 2 + 8#64, 56)] G.fee fun _ heap =>
        Symbolic.Bytes heap (r 2 + 8#64) (Sha256.sha256 bytes))

end BtcLean.Impl.ISA.RV64.Go
