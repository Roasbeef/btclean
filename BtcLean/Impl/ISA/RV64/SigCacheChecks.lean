import BtcLean.Impl.ISA.RV64.SigCacheAllowed
import BtcLean.Impl.ISA.RV64.WitnessSigCheck

/-!
  # What the ECDSA callers of CheckSignature need on RV64

  The callers of CheckSignature in btcd pass the signature cache of the engine.
  `Checks` states, for an ECDSA check, that every call with a cache that the
  service allows returns the verdict. A caller proved from `Checks` covers a
  call without a cache and one with a cache at once.

  A cache entry stands for a BIP340 check when its key has 32 bytes. The ECDSA
  callers in btcd parse the key first, so their key never has this length, and
  a hit of the cache stands for an ECDSA check that passed.

  Checked claims:
  * Without a cache the contract of ecdsaVerify gives this one.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.WitnessVerify (EcdsaCode EcdsaRecord Replied)
open BtcLean.Impl.ISA.SpendImages

/-- CheckSignature, called with a cache that the service allows and an ECDSA
record, returns the verdict. The record names its signature again as the one
for the cache, and the key does not have 32 bytes. The stack of the service
starts below the frames of CheckSignature and verifySigCheck. -/
def Checks (p : Permissions) (lib : Library) (H : GoHeap) (V : Service) : Prop :=
  ∀ (I : Word → Prop) (s : State) (key der hash : List UInt8) (D : Nat),
    Linked p I s.mem (btcdRV64CheckSignatureBase, btcdRV64CheckSignature) →
    Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck) →
    EcdsaCode p I V s.mem → GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem →
    V.depth + 104 ≤ D → s.pc = btcdRV64CheckSignatureBase →
    s.regs 1 &&& ~~~1 = s.regs 1 → Allowed p V.allows I s.mem (s.regs 10) →
    EcdsaRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 11) key der hash →
    SliceAt (fun x => p.readable x ∧ I x) s.mem (s.regs 11 + 56) der → key.length ≠ 32 →
    key.length ≤ 520 ∧ der.length < 520 → hash.length = 32 → V.fee ≤ H.room s.mem →
    Served p lib (Replied H V.fee (Secp256k1.Ecdsa.verifyEncoded false key der hash) s) s

/-- Without a cache the contract of ecdsaVerify gives the contract of
CheckSignature. -/
theorem checks_nil {p : Permissions} {lib : Library} {H : GoHeap} {V : Service}
    (none : ∀ I m sc, V.allows I m sc → sc = 0) (verifies : Ecdsa.Verifies p lib H V) :
    Checks p lib H V :=
  fun _ _ _ _ _ _ check code given frame deep pc even cache record _ _ short digest room =>
    WitnessVerify.checkRun check code verifies given frame deep pc even
      (none _ _ _ cache.here) record short digest room

end BtcLean.Impl.ISA.RV64.SigCache
