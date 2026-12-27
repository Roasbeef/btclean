import BtcLean.Impl.ISA.X86.SigCacheChecks
import BtcLean.Impl.ISA.X86.SigCacheSchnorr

/-!
  # What the Taproot callers of CheckSignature need on x86-64

  `TapChecks` states, for a BIP340 check in the frame shape of the Taproot
  verifier, that every call with a cache that `C` allows returns the verdict.
  The caches that `C` allows may depend on the inputs and the memory at the
  call.

  Checked claims:
  * Without a cache the Schnorr calls give the contract.
  * With a cache that finds only checks that pass, they give it for 136 bytes
    of stack more than the cache needs, and for two fees of the cache.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (SchnorrRecord)
open BtcLean.Impl.ISA.X86.Taproot (Judged checkRun)

/-- CheckSignature, called in the frame of the Taproot verifier with a cache
that `C` allows and a Schnorr record, returns the BIP340 verdict. With a cache
memmove is linked, the record also holds the signature for the cache, whose
first 64 bytes are the signature, and the key has 32 bytes. The caches that `C`
allows may depend on the inputs and the memory at the call. The frame has at
least `D` bytes below it, and the call takes at most `fee` from the heap. -/
def TapChecks (p : Permissions) (lib : Library) (H : GoHeap) (D most fee : Nat)
    (C : (Word → Prop) → Memory → Word → Prop) : Prop :=
  Canonical p →
  ∀ (I : Word → Prop) (S g link : Word) (s : State) (key sig hash : List UInt8) (D' : Nat),
    Linked p I s.mem (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature) →
    Linked p I s.mem (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck) →
    Linked p I s.mem (btcdAMD64SchnorrVerifyBase, btcdAMD64SchnorrVerify) →
    GoFrame p H ⟨S, D', 0⟩ g I s.mem s.mem → D ≤ D' → writerAssert.Cached p H s.mem →
    Calls btcdAMD64CheckSignatureBase link S g s → C I s.mem (s.regs 0) →
    SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 3) key sig hash →
    (s.regs 0 ≠ 0 → Linked p I s.mem (btcdAMD64MemmoveBase, btcdAMD64Memmove) ∧
      ∃ whole, SliceAt (fun x => p.readable x ∧ I x) s.mem (s.regs 3 + 56) whole ∧
        key.length = 32 ∧ whole.take 64 = sig) → key.length ≤ most ∧ sig.length ≤ most →
    hash.length = 32 → (key.length = 32 → readLE s.mem (s.regs 3 + 8) 8 ≠ 0) →
    fee ≤ H.room s.mem →
    Served p lib (Judged p H fee link S g s.mem (Secp256k1.Schnorr.verify key hash sig)) s

variable {p : Permissions} {lib : Library} {H : GoHeap} {dc e most fee feeC : Nat}

/-- Without a cache the Schnorr calls give the contract of CheckSignature in
the frame of the Taproot verifier. -/
theorem tapChecks_nil (calls : SchnorrCalls p lib H e most fee) :
    TapChecks p lib H (e + 128) most fee fun _ _ sc => sc = 0 :=
  fun user _ _ _ _ _ _ _ _ _ check code verify frame deep cached call none record _ short digest
    full room =>
    checkRun user check code verify calls frame cached deep call none record short digest full
      room

/-- With a cache that finds only checks that pass, the Schnorr calls, memmove
and the contracts of the cache give the contract of CheckSignature in the frame
of the Taproot verifier, for any such cache and also without one. -/
theorem tapChecks_held (calls : SchnorrCalls p lib H e most fee) (copies : Copies p lib H) :
    TapChecks p lib H (264 + dc + e) most (feeC + fee + feeC) fun I m sc =>
      Held p lib H dc feeC I m sc :=
  fun user _ _ _ _ _ _ _ _ _ check code verify frame deep cached call cache record facts short
    digest full room => by
    rcases cache with none | ⟨nonzero, cache⟩
    · exact (checkRun user check code verify calls frame cached (by omega) call none record short
        digest full (by omega)).bind fun t ⟨run, bit, effect⟩ =>
          .done ⟨run, bit, effect.weaken (by omega)⟩
    obtain ⟨move, whole, forCache, xonly, part⟩ := facts nonzero
    exact checkCachedRun user check code verify calls frame cached deep call cache copies move
      rfl nonzero record forCache xonly part short digest full room

end BtcLean.Impl.ISA.X86.SigCache
