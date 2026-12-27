import BtcLean.Impl.ISA.RV64.SchnorrCheck
import BtcLean.Impl.ISA.RV64.SigCacheAllowed

/-!
  # What the Taproot callers of CheckSignature need on RV64

  The Taproot verifier describes its Schnorr check in a record whose signature
  for the cache is the whole witness signature, with or without its hash type
  byte. The verifier parses the key and the signature first, so the key has 32
  bytes and the signature is the first 64 bytes of the one for the cache. A hit
  of the cache then stands for this check.

  `TapChecks` states, for a BIP340 check, that every call with a cache that `C`
  allows returns the verdict. `TapCache` states it for the cache of one caller.

  Checked claims:
  * Without a cache the Schnorr calls give the contract.
  * A cache that serves a caller also serves its callees.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Taproot (Judged)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (SchnorrRecord)

/-- CheckSignature, called with a cache that `C` allows and a Schnorr record,
returns the BIP340 verdict. With a cache the record also holds the signature
for the cache, whose first 64 bytes are the signature, and the key has 32
bytes. The call has `depth` bytes of stack below the frames of CheckSignature
and verifySigCheck and takes at most `fee` from the heap. -/
def TapChecks (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (C : (Word → Prop) → Memory → Word → Prop) : Prop :=
  ∀ (I : Word → Prop) (s : State) (key sig hash : List UInt8) (D : Nat),
    Linked p I s.mem (btcdRV64CheckSignatureBase, btcdRV64CheckSignature) →
    Linked p I s.mem (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck) →
    Linked p I s.mem (btcdRV64SchnorrVerifyBase, btcdRV64SchnorrVerify) →
    GoFrame p H ⟨s.regs 2, D, 0⟩ (s.regs 27) I s.mem s.mem → depth + 104 ≤ D →
    writerAssert.Cached p H s.mem → s.pc = btcdRV64CheckSignatureBase →
    s.regs 1 &&& ~~~1 = s.regs 1 → Allowed p C I s.mem (s.regs 10) →
    SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 11) key sig hash →
    (s.regs 10 ≠ 0 → ∃ whole,
      SliceAt (fun x => p.readable x ∧ I x) s.mem (s.regs 11 + 56) whole ∧ key.length = 32 ∧
        whole.take 64 = sig) →
    key.length ≤ most ∧ sig.length ≤ most → hash.length = 32 →
    (key.length = 32 → readLE s.mem (s.regs 11 + 8) 8 ≠ 0) → fee ≤ H.room s.mem →
    Served p lib (Judged p H fee (Secp256k1.Schnorr.verify key hash sig) s) s

/-- Without a cache the Schnorr calls give the contract. -/
theorem tapChecks_nil {p : Permissions} {lib : Library} {H : GoHeap} {e most fee : Nat}
    {C : (Word → Prop) → Memory → Word → Prop} (none : ∀ I m sc, C I m sc → sc = 0)
    (calls : SchnorrCalls p lib H e most fee) : TapChecks p lib H e most fee C :=
  fun _ _ _ _ _ _ check code verify frame deep cached pc even cache record _ short digest full
    room => Taproot.checkRun check code verify calls frame cached deep pc even
      (none _ _ _ cache.here) record short digest full room

/-- CheckSignature returns the BIP340 verdict with the cache at `sc`, for the
inputs `I` with the values of `start`. -/
def TapCache (p : Permissions) (lib : Library) (H : GoHeap) (depth most fee : Nat)
    (I : Word → Prop) (start : Memory) (sc : Word) : Prop :=
  ∃ C, TapChecks p lib H depth most fee C ∧ Allowed p C I start sc

/-- The fact stays true while the inputs do, also with more inputs. -/
theorem TapCache.now {p : Permissions} {lib : Library} {H : GoHeap} {depth most fee : Nat}
    {I J : Word → Prop} {start heap : Memory} {sc : Word}
    (h : TapCache p lib H depth most fee I start sc) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = start x) : TapCache p lib H depth most fee J heap sc :=
  have ⟨C, checks, allowed⟩ := h
  ⟨C, checks, allowed.now sub same⟩

/-- Without a cache the Schnorr calls suffice. -/
theorem TapCache.none {p : Permissions} {lib : Library} {H : GoHeap} {e most fee : Nat}
    {I : Word → Prop} {start : Memory} {sc : Word} (calls : SchnorrCalls p lib H e most fee)
    (zero : sc = 0) : TapCache p lib H e most fee I start sc :=
  ⟨fun _ _ sc => sc = 0, tapChecks_nil (fun _ _ _ h => h) calls, .none (fun _ _ => rfl) zero⟩

end BtcLean.Impl.ISA.RV64.SigCache
