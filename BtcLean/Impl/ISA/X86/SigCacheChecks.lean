import BtcLean.Impl.ISA.X86.SigCacheSchnorr

/-!
  # What the callers of CheckSignature need on x86-64

  The callers of CheckSignature in btcd pass the signature cache of the engine.
  `Checks` states, for an ECDSA check, that every call with a cache that `C`
  allows returns the verdict, with `depth` bytes of stack and at most `fee`
  from the heap. `TapChecks` states the same for a BIP340 check in the frame
  shape of the Taproot verifier.

  Without a cache, `Ecdsa.Needs` gives both. With a cache whose hits pass, the
  same needs, memmove and the contracts of the cache give them for more stack
  and heap. A caller proved from `Checks` covers both cases at once.

  Checked claims:
  * Without a cache the needs of the verifier give both contracts.
  * With a cache that finds only checks that pass, they give them for 136
    bytes of stack more than the cache needs, and for two fees of the cache.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Ecdsa (Record verdict checkSignature_run)
open BtcLean.Impl.ISA.Taproot (SchnorrRecord)
open BtcLean.Impl.ISA.X86.Taproot (Judged checkRun)

/-- CheckSignature, entered with a cache that `C` allows and an ECDSA record
whose signature for the cache is its signature and whose key does not have 32
bytes, returns the verdict. It has `depth` bytes of stack, takes at most `fee`
from the heap and writes only its argument slots. -/
def Checks (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (C : Word → Prop) : Prop :=
  ∀ (s : State) (a : Word) (key der msg : List UInt8),
    GoEnter p H depth 24 btcdAMD64CheckSignatureBase btcdAMD64CheckSignature I start s →
    C (s.regs 0) → s.regs 3 = a → Record p H ⟨s.regs 4, depth, 24⟩ s.mem a key der msg →
    readLE s.mem (a + word 56) 8 = readLE s.mem (a + word 32) 8 →
    readLE s.mem (a + word 64) 8 = readLE s.mem (a + word 40) 8 →
    readLE s.mem (a + word 72) 8 = readLE s.mem (a + word 48) 8 →
    msg.length = 32 → key.length ≤ 520 → der.length < 520 → key.length ≠ 32 →
    fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ (t.regs 0).truncate 8 = verdict key der msg ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] fee s.mem t.mem) s

/-- CheckSignature, called in the frame of the Taproot verifier with a cache
that `C` allows and a Schnorr record that also holds the signature for the
cache, returns the BIP340 verdict. The caches that `C` allows may depend on
the inputs and the memory at the call. The frame has `D` bytes below it, and
the call takes at most `fee` from the heap. -/
def TapChecks (p : Permissions) (lib : Library) (H : GoHeap) (D most fee : Nat)
    (C : (Word → Prop) → Memory → Word → Prop) : Prop :=
  Canonical p →
  ∀ (I : Word → Prop) (S g link : Word) (s : State) (key sig hash whole : List UInt8),
    Linked p I s.mem (btcdAMD64CheckSignatureBase, btcdAMD64CheckSignature) →
    Linked p I s.mem (btcdAMD64VerifySigCheckBase, btcdAMD64VerifySigCheck) →
    Linked p I s.mem (btcdAMD64SchnorrVerifyBase, btcdAMD64SchnorrVerify) →
    Linked p I s.mem (btcdAMD64MemmoveBase, btcdAMD64Memmove) →
    GoFrame p H ⟨S, D, 0⟩ g I s.mem s.mem → writerAssert.Cached p H s.mem →
    Calls btcdAMD64CheckSignatureBase link S g s → C I s.mem (s.regs 0) →
    SchnorrRecord (fun x => p.readable x ∧ I x) s.mem (s.regs 3) key sig hash →
    SliceAt (fun x => p.readable x ∧ I x) s.mem (s.regs 3 + 56) whole →
    key.length = 32 → whole.take 64 = sig → key.length ≤ most ∧ sig.length ≤ most →
    hash.length = 32 → (key.length = 32 → readLE s.mem (s.regs 3 + 8) 8 ≠ 0) →
    fee ≤ H.room s.mem →
    Served p lib (Judged p H fee link S g s.mem (Secp256k1.Schnorr.verify key hash sig)) s

variable {p : Permissions} {lib : Library} {H : GoHeap} {d dc e most fee feeC : Nat}
  {I : Word → Prop} {start : Memory}

/-- Without a cache the needs of the ECDSA verifier give the contract of
CheckSignature for 120 more bytes of stack. -/
theorem checks_nil (needs : Ecdsa.Needs p lib H d fee I start) :
    Checks p lib H (120 + d) fee I start (· = 0) :=
  fun _ _ _ _ _ enter none at_ record _ _ _ size few short _ room =>
    checkSignature_run enter needs le_rfl none at_ record size few short room

/-- With a cache that finds only checks that pass, the needs of the ECDSA
verifier, memmove and the contracts of the cache give the contract of
CheckSignature, for any such cache and also without one. -/
theorem checks_held (needs : Ecdsa.Needs p lib H d fee I start) (copies : Copies p lib H)
    (moveCode : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)) :
    Checks p lib H (256 + dc + d) (feeC + fee + feeC) I start (Held p lib H dc feeC I start) :=
  fun _ _ _ _ _ enter cache at_ record sig0 sig1 sig2 size few short parses room =>
    checkSignature_held enter needs cache copies moveCode le_rfl at_ record sig0 sig1 sig2 size
      few short parses room

/-- Without a cache the Schnorr calls give the contract of CheckSignature in
the frame of the Taproot verifier. -/
theorem tapChecks_nil (calls : SchnorrCalls p lib H e most fee) :
    TapChecks p lib H (e + 128) most fee fun _ _ sc => sc = 0 :=
  fun user _ _ _ _ _ _ _ _ _ check code verify _ frame cached call none record _ _ _ short digest
    full room =>
    checkRun user check code verify calls frame cached le_rfl call none record short digest full
      room

/-- With a cache that finds only checks that pass, the Schnorr calls, memmove
and the contracts of the cache give the contract of CheckSignature in the frame
of the Taproot verifier, for any such cache and also without one. -/
theorem tapChecks_held (calls : SchnorrCalls p lib H e most fee) (copies : Copies p lib H) :
    TapChecks p lib H (264 + dc + e) most (feeC + fee + feeC) fun I m sc =>
      Held p lib H dc feeC I m sc :=
  fun user _ _ _ _ _ _ _ _ _ check code verify move frame cached call cache record forCache xonly
    part short digest full room =>
    checkHeldRun user check code verify calls frame cached le_rfl call cache copies move record
      forCache xonly part short digest full room

end BtcLean.Impl.ISA.X86.SigCache
