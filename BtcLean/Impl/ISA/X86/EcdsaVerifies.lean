import BtcLean.Crypto.Secp256k1.Ecdsa
import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.RV64.EcdsaSlice
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The ECDSA call of btcd on x86-64

  VerifySigCheck passes the public key, the signature and the digest to the
  verifier of the btcec package. This is the contract of that call.
-/

namespace BtcLean.Impl.ISA.X86.Ecdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.SpendImages

/-- The low byte of a returned verdict. -/
def verdict (key der msg : List UInt8) : BitVec 8 :=
  if Secp256k1.Ecdsa.verifyEncoded false key der msg then 1 else 0

/-- The verifier returns the verdict for every key and signature that a script
can hold. The call has `depth` bytes of stack below its return address and
takes at most `fee` from the heap. -/
def Verifies (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) : Prop :=
  ∀ (key der msg : List UInt8) (s : State),
    GoEnter p H depth 80 btcdAMD64ECDSAVerifyBase btcdAMD64ECDSAVerify I start s →
    Slice (Reads p H ⟨s.regs 4, depth, 80⟩ s.mem) s.mem (s.regs 0) (s.regs 3) (s.regs 1) key →
    Slice (Reads p H ⟨s.regs 4, depth, 80⟩ s.mem) s.mem (s.regs 7) (s.regs 6) (s.regs 8) der →
    Slice (Reads p H ⟨s.regs 4, depth, 80⟩ s.mem) s.mem (s.regs 9) (s.regs 10) (s.regs 11) msg →
    msg.length = 32 → key.length ≤ 520 → der.length < 520 → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ (t.regs 0).truncate 8 = verdict key der msg ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 72)] fee s.mem t.mem) s

end BtcLean.Impl.ISA.X86.Ecdsa
